import Definitions.Def_Foundations_RandomNonceExposeWire

namespace Foundations.RandomNonceExposeMachine
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib CSM NonceRouteWorkspace NonceSealTape RandomNonceExposeWire

def scale (E : Cipher.Params) (T v R : ℕ) := T+v+R+EtMR.maxL E.msgLens+1

noncomputable def handler (E : Cipher.Params) (T v R : ℕ) :=
  let n := scale E T v R
  let C := carrier n
  let P := pre n v
  let S := post E T n
  ExchangeRoutine.routine C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R
    (4*nn C+4+P.cost+S.cost) false

noncomputable def response (E : Cipher.Params) (q c z : W) :=
  RandomNonceResponseTape.publish (EtMM.flagW (CPACipher.lorPair E false q).isSome) c z

noncomputable def joint {σ : Type} (E : Cipher.Params) (v R : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 1 × W) (s : Unit × σ) :=
  (uniformWord v).bind fun z => (O q s.2).map (fun a => (response E q.2 (a.1.take R) z,(),a.2))

noncomputable def fromSaved (x : W × W) := (decodeTuple 2 x.2).getD 1 []

theorem saved (q z : W) : fromSaved (fields q z)=z := by
  change (decodeTuple [q,z].length (encodeTuple [q,z])).getD 1 []=z
  rw [decodeTuple_encodeTuple]
  rfl

theorem saved' (q z : W) : fromSaved (q,encodeTuple [q,z]) = z := saved q z

theorem response_len (E : Cipher.Params) (q c z : W) : (response E q c z).length≤2*(z.length+c.length)+2 := by
  unfold response RandomNonceResponseTape.publish
  split <;> simp [GGM.length_encodeTuple'] <;> omega

theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (E : Cipher.Params)
    (T v R : ℕ) (q : W) (hq : q.length≤T) :
    Relay.FwdRuns O (handler E T v R) (Inline.layout q [] [])
      (fun u => (joint E v R O (0,q) ((),u)).map fun z => (Inline.layout q z.1 [],z.2.2)) := by
  let n := scale E T v R
  let C := carrier n
  let P := pre n v
  let S := post E T n
  let B := 4*nn C+4+P.cost+S.cost
  let μ := (uniformWord v).map (fields q)
  let out := fun (x : W × W) (a : W) => PMF.pure (response E q (a.take R) (fromSaved x),([] : W))
  have hn : 4096*n≤nn C := by rw [show nn C = _ from width_eq n];omega
  have ht : T+1≤n := by dsimp [n,scale];omega
  have hv : v≤n := by dsimp [n,scale];omega
  have ha : R≤n := by dsimp [n,scale];omega
  have hm : EtMR.maxL E.msgLens≤n := by dsimp [n,scale];omega
  have hq' : q.take (T+1)=q := List.take_of_length_le (by omega)
  have hlim : CommitQuery.limit C R=R := Nat.min_eq_left (by omega)
  have hstep := RandomNonceExchange.step C O 0 (padded P S) P S (pad_left ..) (pad_right ..)
    T R B q [] μ (by omega) (by simp) (by dsimp [B];omega)
    (by have := Machine.time_le_cost P;dsimp [B];omega) (by have := Machine.time_le_cost S;dsimp [B];omega)
    (by simp [LocalRoutine.input,B,hq',GGM.length_encodeTuple'];omega)
    (by simp only [LocalRoutine.input,Bool.false_eq_true,ite_false,hq'];exact pre_law n v q (by omega) hv)
    (by
      intro x hx;obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      have := BitString.length_of_mem_support_uniformList hz
      simp [fields,GGM.length_encodeTuple'];omega)
    out
    (by
      intro x hx a;obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      have hz' := BitString.length_of_mem_support_uniformList hz
      simpa only [S,hlim,out,PMF.pure_map,saved,saved',fields,←encodeTuple_cons,response] using
        post_law E T n (a.take R) q z ((List.length_take_le ..).trans ha) hq (by omega) (by omega) hm (by omega))
    (by
      intro x hx a r hr;obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      have hz' := BitString.length_of_mem_support_uniformList hz
      rw [PMF.mem_support_pure_iff] at hr;subst r
      have h := response_len E q (a.take R) z
      have h' := List.length_take_le R a
      simp [saved];omega)
  change Relay.FwdRuns O (handler E T v R) (Inline.layout q [] []) _ at hstep
  simpa only [joint,μ,out,PMF.map_bind,PMF.bind_map,PMF.pure_map,PMF.map_comp,Function.comp_def,
    saved,saved',←PMF.bind_pure_comp,fields,PMF.bind_bind,PMF.pure_bind,Function.comp_def] using hstep

noncomputable def raw (E : Cipher.Params) (v R : ℕ) (A : Machine 1) :=
  let H := handler E A.time v R
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time (2*(v+R)+2)

theorem run {σ : Type} (E : Cipher.Params) (v R : ℕ) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (x : W) (u : σ) : (raw E v R A).runWith O x u =
      (A.runWith (joint E v R O) x ((),u)).map fun z => (z.1,z.2.2) := by
  apply InlineFwd.runWith_fwdMachine _ A [] _ _ O (fun _ : Unit => []) (fun _ => True) _
  · intro _;rfl
  · rintro o q ⟨⟩ hq _
    obtain rfl : o=0 := Subsingleton.elim ..
    exact transaction O E A.time v R q hq
  · intro op q s t hq hs z hz
    obtain ⟨w,hw,hz⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    have hl := BitString.length_of_mem_support_uniformList hw
    have h := response_len E q (a.1.take R) w
    have h' := List.length_take_le R a.1
    exact ⟨trivial,by dsimp only;omega⟩
  · trivial
  · rfl

noncomputable def work (E : Cipher.Params) (T v R : ℕ) :=
  let n := scale E T v R
  4*(nn (carrier 0)+4096*n)+4+preBound n v+postBound E T n+2*(v+R)+2

theorem raw_cost (E : Cipher.Params) (v R : ℕ) (A : Machine 1) :
    (raw E v R A).cost≤RedJointCost.factorFor 1 1*(work E A.time v R)^20*A.cost := by
  let T := A.time
  let n := scale E T v R
  let C := carrier n
  let P := pre n v
  let S := post E T n
  let B := 4*nn C+4+P.cost+S.cost
  let H := handler E T v R
  let Y := work E T v R
  have hp : P.cost≤preBound n v := pre_cost ..
  have hs : S.cost≤postBound E T n := post_cost ..
  have he : nn C=nn (carrier 0)+4096*n := width_eq n
  have hB : B≤Y := by dsimp only [B,Y,work];rw [he];change _ ≤ 4*(nn (carrier 0)+4096*n)+4+preBound n v+postBound E T n+2*(v+R)+2;omega
  have h₁ : 1≤Y := by dsimp [B] at hB;omega
  have hT : T≤n := by dsimp [n,scale];omega
  have hx : H.time≤1000000*Y^2 ∧ Fintype.card H.State≤1000000*Y^2 :=
    RedJointCost.exchange C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R B Y false
      h₁ (by dsimp [B] at hB;omega) (by dsimp [B] at hB;omega) hB
      (by dsimp [B] at hB;omega) (by dsimp [B] at hB;omega)
  have hk : 3^max P.tapes S.tapes ≤ Y := by
    rcases le_total P.tapes S.tapes with h|h
    · rw [max_eq_right h];have := EtMR.pow_tapes_le S;dsimp [B] at hB;omega
    · rw [max_eq_left h];have := EtMR.pow_tapes_le P;dsimp [B] at hB;omega
  have hl : 2*(v+R)+2≤Y := by dsimp [Y,work];omega
  apply (InlineFwd.cost_fwdMachine_le ..).trans
  exact Nat.mul_le_mul_right _ (RedJointCost.factorFor_le (fun _ : Fin 1 => H) _ _ Y h₁ hk (fun _ => hx.2) hx.1 hl)

noncomputable def machine (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (R : ℕ) (A : Machine 1) :=
  (raw E F.inLen R A).fixInput (Cipher.paramsWord (RandomNonceCipher.params s F E))

theorem cost (s : ℕ) (F : PRF.Params) (E : Cipher.Params) (R : ℕ) (A : Machine 1) :
    (machine s F E R A).cost≤fixFactor (Cipher.paramsWord (RandomNonceCipher.params s F E)).length *
      (RedJointCost.factorFor 1 1*(work E A.time F.inLen R)^20*A.cost) :=
  (Machine.cost_fixInput_le ..).trans (Nat.mul_le_mul_left _ (raw_cost ..))

end Foundations.RandomNonceExposeMachine
