import Definitions.Def_Foundations_DistinctECBQueue
import Definitions.Def_Foundations_CBC_Impl

/-! # Runtime encryption and decryption for a fixed number of ECB blocks
Each machine parses the framed key and message at runtime. The same evaluator
is re-entered on each block. Correctness applies also to repeated blocks. -/
namespace Foundations.DistinctECB.Runtime
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing RevocationTree
open RevocationTree.SenderPrep (arg)
open GGMHM GlueP

def params (s : ℕ) (p : BlockCipher.Params) (t : ℕ) : Cipher.Params :=
  ⟨s,p.keyLen,{t*p.blockLen}⟩

def N (s : ℕ) (p : BlockCipher.Params) (t : ℕ) :=
  4*((Cipher.paramsWord (params s p t)).length+(BlockCipher.paramsWord p).length+
     p.keyLen+p.blockLen+t*p.blockLen+2)

noncomputable def pipeline (s : ℕ) (p : BlockCipher.Params) (t : ℕ) (M : Machine) :=
  let n := N s p t
  let F := n+M.time
  (Queue.machine (BlockCipher.paramsWord p) p.blockLen n t).andThenLin
    (Batch.machine M (PRFOutputBlocks.Tape.finish F t) F t 0)

noncomputable def costBound (s : ℕ) (p : BlockCipher.Params) (t : ℕ) (M : Machine) :=
  let n := N s p t
  let F := n+M.time
  let C := Batch.capacity F (t+0)
  500000*(KM*(30*n+t*(22*n+4*p.blockLen+(BlockCipher.paramsWord p).length+20)+20)^2)*
    (MLoop.loopC (Batch.rotate C) (PRFOutputBlocks.Tape.finish F t) C t * M.cost^6)

theorem cost (s : ℕ) (p : BlockCipher.Params) (t : ℕ) (M : Machine) :
    (pipeline s p t M).cost ≤ costBound s p t M :=
  (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Queue.cost ..)) (Batch.machine_cost ..))

theorem pipeline_run (s : ℕ) (p : BlockCipher.Params) (M : Machine)
    (k : Word) (hk : k.length = p.keyLen) (xs : List Word) (hw : ∀ x ∈ xs, x.length = p.blockLen) :
    (pipeline s p xs.length M).run (encodeTuple [Cipher.paramsWord (params s p xs.length),k,xs.flatten]) =
      (Batch.allCalls M (xs.map (arg (BlockCipher.paramsWord p) k))).map
        (fun ys => encodeTuple [ys.flatten]) := by
  let t := xs.length
  let n := N s p t
  let F := n+M.time
  let args := xs.map (arg (BlockCipher.paramsWord p) k)
  have hl : args.length = t := by simp [args,t]
  have hflat := PRFOutputBlocks.Tape.flat_length xs p.blockLen (fun x h => (hw x h).le)
  have hi : (encodeTuple [Cipher.paramsWord (params s p t),k,xs.flatten]).length ≤ n := by
    simp only [n,N,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,hk]
    dsimp only [t]; omega
  have ha (x : Word) (hx : x ∈ xs) : (arg (BlockCipher.paramsWord p) k x).length ≤ n := by
    simp only [n,N,arg,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,hk,hw x hx];omega
  have hh := Batch.run_machine M (PRFOutputBlocks.Tape.finish F t) F args [] (Nat.le_add_left ..)
    (fun y hy => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (by simpa [args] using hy : y ∈ xs.map _)
      exact (ha _ hx).trans (Nat.le_add_right ..))
  simp only [List.length_nil,List.append_nil,List.nil_append,hl] at hh
  rw [pipeline,Machine.run_andThenLin,Queue.machine_run _ _ _ _ _ _ hi hw ha,PMF.pure_bind]
  change (Batch.machine _ _ F t 0).run (encodeTuple args) = _
  rw [hh,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro ys hy
  obtain ⟨hy',hw'⟩ := PRFOutputBlocks.Generator.calls_support M args ys hy
  rw [← hl,← hy',PRFOutputBlocks.Tape.finish_run _ _ (fun y h => (hw' y h).trans (Nat.le_add_left ..))]
  rfl

private theorem detP (P : Prog 42) (hc : P.CoinFree) (n : ℕ) : (pM P n).Deterministic :=
  Kit.deterministic_machineC (.prog P) hc _ _ _

noncomputable def impl (s : ℕ) (p : BlockCipher.Params) (t : ℕ) (E : Impl BlockCipher.sig) : Impl Cipher.sig where
  machine a := pipeline s p t (Call.single (E.machine a))
  deterministic := by
    intro a _
    apply Carry.deterministic_andThenLin
    · apply detP
      exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(Queue.core_flags ..).2⟩
    · apply MLoop.deterministic_loopMachine
      · apply Carry.deterministic_andThenLin
        · apply E.deterministic
          unfold BlockCipher.sig;split <;> rfl
        · exact detP _ (ElGamalM.cf_dec1P ..) _
      · exact detP _ (Batch.flags _).2 _
      · exact detP _ (PRFOutputBlocks.Tape.finish_flags ..).2 _

theorem calls_pure (M : Machine) (f : Word → Word) (xs : List Word) (g : Word → Word)
    (h : ∀ x ∈ xs, M.run (g x) = PMF.pure (f x)) :
    Batch.allCalls M (xs.map g) = PMF.pure (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Batch.allCalls,h x (.head ..),ih (fun z hz => h z (.tail _ hz)),PMF.pure_bind,PMF.pure_map]

theorem enc (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (k : Word)
    (hk : k.length = p.keyLen) (xs : List Word) (hw : ∀ x ∈ xs, x.length = p.blockLen) :
    Cipher.enc (params s p xs.length) (impl s p xs.length E) k xs.flatten =
      PMF.pure ((xs.map (CBCI.eF p E k)).flatten) := by
  rw [Cipher.enc,Glue.out1_eq_map _ _ rfl]
  change ((pipeline s p xs.length (Call.single (E.machine BlockCipher.Alg.enc))).run _).map _ = _
  rw [pipeline_run s p _ k hk xs hw,calls_pure _ (CBCI.eF p E k) _ _ (by
    intro x _
    rw [Call.single_run,← CBCI.enc_eq_eF,BlockCipher.enc,Glue.out1_eq_map _ _ rfl];rfl),
    PMF.pure_map,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]

theorem dec (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (k : Word)
    (hk : k.length = p.keyLen) (xs : List Word) (hw : ∀ x ∈ xs, x.length = p.blockLen) :
    Cipher.dec (params s p xs.length) (impl s p xs.length E) k xs.flatten =
      PMF.pure ((xs.map (CBCI.dF p E k)).flatten) := by
  rw [Cipher.dec,Glue.out1_eq_map _ _ rfl]
  change ((pipeline s p xs.length (Call.single (E.machine BlockCipher.Alg.dec))).run _).map _ = _
  rw [pipeline_run s p _ k hk xs hw,calls_pure _ (CBCI.dF p E k) _ _ (by
    intro x _
    rw [Call.single_run,← CBCI.dec_eq_dF,BlockCipher.dec,Glue.out1_eq_map _ _ rfl];rfl),
    PMF.pure_map,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]

theorem split_words (n t : ℕ) (m : Word) (hm : m.length = t*n) :
    ∃ xs : List Word, xs.length = t ∧ (∀ x ∈ xs, x.length = n) ∧ xs.flatten = m := by
  induction t generalizing m with
  | zero =>
    have he : m = [] := by simpa using hm
    exact ⟨[],rfl,by simp,he.symm⟩
  | succ t ih =>
    rw [Nat.succ_mul] at hm
    obtain ⟨xs,hl,hw,hf⟩ := ih (m.drop n) (by simp [hm])
    refine ⟨m.take n :: xs,by simp [hl],?_,by simp [hf]⟩
    simpa [List.length_take,hm] using hw

theorem correct (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (hc : BlockCipher.Correct p E) (t : ℕ) :
    Cipher.Correct (params s p t) (impl s p t E) := by
  intro k m hk hm
  have hl : m.length = t*p.blockLen := by simpa [Cipher.IsMsg,HasLen,params] using hm
  obtain ⟨xs,rfl,hw,rfl⟩ := split_words _ _ _ hl
  let ys := xs.map (CBCI.eF p E k)
  have hy : ∀ y ∈ ys, y.length = p.blockLen := by
    intro y h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact (hc k x hk (hw x hx)).1 _ (by rw [CBCI.enc_eq_eF];simp)
  have hd : ys.map (CBCI.dF p E k) = xs := by
    change (xs.map _).map _ = xs
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (l := xs)]
    apply List.map_congr_left
    intro x hx
    have h := CBC.dec_enc p E hc k x _ hk (hw x hx) (CBCI.enc_eq_eF p E k x)
    rw [CBCI.dec_eq_dF] at h
    exact CBCI.pure_inj' h
  have hd' := dec s p E k hk ys hy
  rw [show ys.length = xs.length from List.length_map ..,hd] at hd'
  rw [Cipher.decryptLaw,enc s p E k hk xs hw,PMF.pure_bind,hd']
  exact PMF.pure_apply_self _

theorem collect_pure (p : BlockCipher.Params) (E : Impl BlockCipher.sig) (k : Word)
    (xs : List Word) (hw : ∀ x ∈ xs, x.length = p.blockLen) :
    PRFOutputBlocks.collect (PRPSwitch.prfParams 0 p.keyLen p.blockLen) (BlockCipher.enc p E k) xs =
      PMF.pure (xs.map (CBCI.eF p E k)).flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [PRFOutputBlocks.collect,PRF.evalOracle,PRPSwitch.prfParams,hw x (.head ..),
      CBCI.enc_eq_eF,PMF.pure_bind,PMF.pure_map] at ih ⊢
    rw [ih (fun y hy => hw y (.tail _ hy)),PMF.pure_map]

theorem cipher_law (s : ℕ) (p : BlockCipher.Params) (E : Impl BlockCipher.sig)
    (t : ℕ) (e : Fin t ↪ BitString p.blockLen) :
    Cipher.cipherLaw (params s p t) (impl s p t E) (PRFOutputBlocks.points e).flatten =
      ciphertext p t e (BlockCipher.realPerm p E) := by
  have hx : ∀ x ∈ PRFOutputBlocks.points e, x.length = p.blockLen := by
    intro x h; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact PRF.funWord_length _
  have hl : (PRFOutputBlocks.points e).length = t := by simp [PRFOutputBlocks.points]
  rw [Cipher.cipherLaw,ciphertext,BlockCipher.realPerm,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have he := enc s p E k (BitString.length_of_mem_support_uniformList hk) _ hx
  rw [hl] at he
  exact he.trans (collect_pure p E k _ hx).symm

end Foundations.DistinctECB.Runtime
