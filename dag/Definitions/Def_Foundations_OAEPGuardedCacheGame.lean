import Definitions.Def_Foundations_OAEPGuardedReject
import Definitions.Def_Foundations_OAEPGuardedSearch
import Definitions.Def_Foundations_OAEPChecksumGames
import Definitions.Def_Foundations_OAEPChallengeClients

/-! Reject guarded OAEP decryptions unless both unmasking addresses were
already present before the request. Both games keep the same lazy hash
updates even when returning failure. -/
namespace Foundations.OAEPGuardedCacheGame
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPGuardedGame OAEPMaskingROM
open scoped ENNReal

noncomputable def read (f : Format) (t v : Word) : ROM.Game (Option Word) := fun st =>
  (unpad f.h f.z (t,v) st).map fun z =>
    (if (st.table.lookup (true::v)).isSome && (st.table.lookup (false::z.1.1)).isSome then
      OAEPData.read f.z f.digest z.1.2 else none,z.2)

noncomputable def loss (f : Format) (n : ℕ) : ℝ≥0∞ := n*(1/2^f.h)+((2:ℝ≥0∞)^f.h)⁻¹

theorem pair (f : Format) (t v : Word) (ht : t.length=f.h) (hv : v.length=f.z) (st : ROM.State) :
    CloseTo ((unpad f.h f.z (t,v) st).map fun z => (OAEPData.read f.z f.digest z.1.2,z.2))
      (read f t v st) (loss f st.table.length) := by
  cases hr : st.table.lookup (true::v) with
  | none =>
    simpa [read,hr,loss,PMF.map,Function.comp_def] using OAEPGuardedReject.fresh_right f t v st ht hv hr PMF.pure
  | some raw =>
    let r := OTP.xorWord t (raw.take f.h)
    have callLaw := hit (params f.h f.z) true v raw f.h st (by simp [code,params,hv]) hr
    cases hs : st.table.lookup (false::r) with
    | none =>
      have hitSeed : (record false st (code true v)).table.lookup (false::r)=none := hs
      have h := OAEPGuardedReject.fresh_seed f v r _ hv (by simp [r,ht]) hitSeed PMF.pure
      simp only [read,hr,unpad,StateT.bind,StateT.pure,bind,pure,callLaw,PMF.pure_bind,PMF.map_bind,
        PMF.pure_map,show OTP.xorWord t (raw.take f.h)=r from rfl,hs,Option.isSome_none,Bool.and_false,ite_false]
      simpa [OAEPGuardedReject.finish,PMF.map,Function.comp_def] using h.mono
        (show ((2:ℝ≥0∞)^f.h)⁻¹≤loss f st.table.length from le_add_left le_rfl)
    | some seed =>
      simp only [read,hr,unpad,StateT.bind,StateT.pure,bind,pure,callLaw,PMF.pure_bind,PMF.map_bind,
        PMF.pure_map,show OTP.xorWord t (raw.take f.h)=r from rfl,hs,Option.isSome_some,Bool.and_self,ite_true]
      exact (CloseTo.refl _).mono zero_le

noncomputable def decryptCached (f : Format) (D : Trapdoor) (pk sk c : Word) : ROM.Game (Option Word) := do
  let x ← StateT.lift (TDF.invert D.t D.impl sk c)
  let y ← StateT.lift (TDF.eval D.t D.impl pk x)
  if y≠c then return none
  match OAEPData.split f.h f.z x with
  | none => return none
  | some (t,v) => read f t v

theorem port (f : Format) (D : Trapdoor) (pk sk c : Word) (st : ROM.State) :
    CloseTo (decrypt f D pk sk c st) (decryptCached f D pk sk c st) (loss f st.table.length) := by
  simp only [decrypt,decryptCached,StateT.lift,StateT.bind,bind,pure,PMF.bind_bind,PMF.pure_bind]
  apply CloseTo.bind_right;intro x _
  apply CloseTo.bind_right;intro y _
  by_cases bad : y≠c
  · rw [if_pos bad,if_pos bad];exact (CloseTo.refl _).mono zero_le
  rw [if_neg bad,if_neg bad]
  cases h : OAEPData.split f.h f.z x with
  | none => exact (CloseTo.refl _).mono zero_le
  | some c =>
    obtain ⟨t,v⟩ := c
    obtain ⟨ht,hv,_⟩ := OAEPGuardedSearch.split_spec _ _ _ _ _ h
    exact pair f t v ht hv st


private theorem steps {I S α : Type} (L H : I → StateT S PMF Word) (size : S → ℕ)
    (ε : ℝ≥0∞) (T : ℕ) (one : ∀ i s,size s≤3*T → CloseTo (L i s) (H i s) ε)
    (grow : ∀ i s a,a∈(H i s).support → size a.2≤size s+3)
    (P : ProbOracleComp (fun _ : I => Word) α) (n : ℕ) (bound : P.IsQueryBounded n)
    (s : S) (space : size s+3*n≤3*T) :
    CloseTo (ProbOracleComp.runWith L P s) (ProbOracleComp.runWith H P s) (n*ε) := by
  induction bound generalizing s with
  | pure a n => exact (CloseTo.refl _).mono zero_le
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      change CloseTo (ProbOracleComp.runWith L (ProbOracleComp.sample (OracleComp.query m) >>= cont) s)
        (ProbOracleComp.runWith H (ProbOracleComp.sample (OracleComp.query m) >>= cont) s) _
      rw [ProbOracleComp.runWith_sample_bind,ProbOracleComp.runWith_sample_bind]
      exact CloseTo.bind_right _ (fun a _ => ih a s (by simpa using space))
    | inr i =>
      change size s+3*(n+1)≤3*T at space
      change CloseTo ((L i s).bind _) ((H i s).bind _) _
      apply ((one i s (by omega)).bind (fun r hr =>
        ih r.1 r.2 (by have := grow i s r hr;omega))).mono
      change ε+n*ε≤((n+1:ℕ):ℝ≥0∞)*ε
      simp [add_mul,add_comm]

open OAEPChallengeClients OAEPTableGrowth
private theorem growth (valid : Word → Bool) (fresh : Word → ROM.Game Word)
    (dec : Word → ROM.Game (Option Word)) (b : Bool)
    (encG : ∀ m,Adds (fresh m) 3) (decG : ∀ y,Adds (dec y) 3)
    (o : Fin 2 × Word) (s : S) (a : Word × S) (ha : a∈(scheme valid fresh dec b o s).support) :
    size a.2≤size s+3 := by
  unfold scheme at ha
  split at ha
  · split at ha
    · split at ha
      · obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        exact encG _ _ _ hr
      · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;exact Nat.le_add_right _ _
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;exact Nat.le_add_right _ _
  · split at ha
    · obtain rfl := (PMF.mem_support_pure_iff ..).mp ha;exact Nat.le_add_right _ _
    · obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      exact decG _ _ _ hr


noncomputable def game (f : Format) (D : Trapdoor) (A : Machine 3) (b : Bool) :=
  (TDF.keyGen D.t D.impl).bind fun k =>
    ROM.runAdversary (params f.h f.z) A
      (scheme (fun m => decide (OAEPData.valid f.z f.digest m)) (encrypt f D k.1)
        (decryptCached f D k.1 k.2) b)
      (encodeTuple [TDF.paramsWord D.t,unary f.h,unary f.z,f.digest,k.1]) ([],empty)

theorem adaptive (f : Format) (D : Trapdoor) (A : Machine 3) (b : Bool) :
    CloseTo (OAEPGuardedGame.game f D A b) (game f D A b) (A.time*loss f (3*A.time)) := by
  apply CloseTo.bind_right; intro k _
  apply CloseTo.symm
  apply steps _ _ size _ A.time _ _ _ _ (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1
    _ (by simp [size,empty])
  · rintro ⟨op,x⟩ s hs
    refine Fin.lastCases ?_ (fun i => ?_) op
    · exact (CloseTo.refl _).mono zero_le
    · simp only [Fin.lastCases_castSucc]
      unfold scheme
      split
      · exact (CloseTo.refl _).mono zero_le
      · split
        · exact (CloseTo.refl _).mono zero_le
        · apply ((port f D k.1 k.2 x s.2).symm.map _).mono
          unfold loss;gcongr;exact_mod_cast hs
  · rintro ⟨op,x⟩ s a
    refine Fin.lastCases ?_ (fun i => ?_) op
    · intro ha
      change a∈((ROM.hash _ true x s.2).map _).support at ha
      obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      exact (OAEPTableGrowth.hash _ true x _ _ hr).trans (by unfold size;simp)
    · simp only [Fin.lastCases_castSucc]
      apply growth _ _ _ _ _ (guard_dec _ _ _ _)
      intro m
      unfold encrypt
      apply seq (lift _) (k:=3);intro r
      apply seq (k:=0) (n:=3) _ (fun _ => lift _)
      unfold pad
      exact mono (seq (OAEPTableGrowth.call _ _ _ _) (fun _ =>
        seq (OAEPTableGrowth.call _ _ _ _) (fun _ => ret _))) (by decide)
end Foundations.OAEPGuardedCacheGame
