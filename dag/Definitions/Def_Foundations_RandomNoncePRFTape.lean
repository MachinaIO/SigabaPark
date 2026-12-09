import Definitions.Def_Foundations_RandomNonceResponseTape
import Definitions.Def_Foundations_MultiKeyFixedIndex

namespace Foundations.RandomNoncePRFTape
set_option maxHeartbeats 800000
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib CSM NonceRouteWorkspace NonceSealTape
open RandomNonceChallengeTape (fields span pre)
open RandomNonceResponseTape (post publish)

def scale (E : Cipher.Params) (T v R e : ℕ) := span E T v+R+e+(Cipher.paramsWord E).length+1
def answerCap (v e : ℕ) := 2*(v+e)+2

noncomputable def handler (E : Cipher.Params) (J : Impl Cipher.sig) (T v R : ℕ) (b : Bool) :=
  let n := scale E T v R (J.machine Cipher.Alg.enc).cost
  let C := carrier n
  let P := pre E T v b
  let S := post E J n
  ExchangeRoutine.routine C (ops:=1) 0 (padded P S) P S (pad_left ..) (pad_right ..) T R
    (4*nn C+4+P.cost+S.cost) false

noncomputable def out (E : Cipher.Params) (J : Impl Cipher.sig) (R : ℕ) (o : Option W) (x : W × W) (a : W) :=
  (Cipher.enc E J (a.take R) (o.getD [])).map (fun c => (publish (EtMM.flagW o.isSome) c x.1,([] : W)))

noncomputable def joint {σ : Type} (E : Cipher.Params) (J : Impl Cipher.sig) (v R : ℕ) (b : Bool)
    (O : Fin 1 × W → StateT σ PMF W) (q : Fin 1 × W) (u : Unit × σ) :=
  let o := CPACipher.lorPair E b q.2
  ((uniformWord v).map (fields o)).bind fun x => (O (0,x.1) u.2).bind fun (a,t) =>
    (out E J R o x a).map fun r => (r.1,(),t)

theorem bounds (E : Cipher.Params) (J : Impl Cipher.sig) (v R : ℕ) (o : Option W) (x : W × W)
    (hx : x∈((uniformWord v).map (fields o)).support) (a : W) (r : W × W) (hr : r∈(out E J R o x a).support) :
    r.1.length≤answerCap v (J.machine Cipher.Alg.enc).time ∧ r.2=[] := by
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
  obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  have h₁ := BitString.length_of_mem_support_uniformList hz
  have h₂ := ElGamalR.length_out1_le J Cipher.Alg.enc _ _ c hc
  refine ⟨?_,rfl⟩
  change (publish _ c z).length≤_
  unfold publish answerCap
  split <;> simp [GGM.length_encodeTuple'] <;> omega

theorem transaction {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (E : Cipher.Params) (J : Impl Cipher.sig)
    (T v R : ℕ) (b : Bool) (q : W) (hq : q.length≤T) :
    Relay.FwdRuns O (handler E J T v R b) (Inline.layout q [] [])
      (fun u => (joint E J v R b O (0,q) ((),u)).map fun z => (Inline.layout q z.1 [],z.2.2)) := by
  let e := (J.machine Cipher.Alg.enc).cost
  let n := scale E T v R e
  let C := carrier n
  let P := pre E T v b
  let S := post E J n
  let B := 4*nn C+4+P.cost+S.cost
  let o := CPACipher.lorPair E b q
  let μ := (uniformWord v).map (fields o)
  have hn : 4096*n≤nn C := by rw [show nn C = _ from width_eq n];omega
  have ht : T+1≤n := by dsimp [n,scale,span];omega
  have hv : v≤n := by dsimp [n,scale,span];omega
  have ha : R≤n := by dsimp [n,scale];omega
  have hw : (Cipher.paramsWord E).length≤n := by dsimp [n,scale];omega
  have he : (J.machine Cipher.Alg.enc).time≤e := Machine.time_le_cost _
  have he' : e≤n := by dsimp [n,scale];omega
  have hm : (o.getD []).length≤n := by
    cases h : CPACipher.lorPair E b q with
    | none => simp [o,h]
    | some m =>
      obtain ⟨x,y,_,hx,hy,hmsg⟩ := CTRR.lorPair_some E h
      have hl : m.length≤EtMR.maxL E.msgLens := by rw [hmsg];split <;> apply EtMR.le_maxL <;> assumption
      simp only [o,h,Option.getD_some];dsimp [n,scale,span];omega
  have hf : (EtMM.flagW o.isSome).length≤1 := by cases o <;> simp [EtMM.flagW]
  have hq' : q.take (T+1)=q := List.take_of_length_le (by omega)
  have hlim : CommitQuery.limit C R=R := Nat.min_eq_left (by omega)
  have step := RandomNonceExchange.step C O 0 (padded P S) P S (pad_left ..) (pad_right ..)
    T R B q [] μ (by omega) (by simp) (by dsimp [B];omega)
    (by have := Machine.time_le_cost P;dsimp [B];omega) (by have := Machine.time_le_cost S;dsimp [B];omega)
    (by simp [LocalRoutine.input,B,hq',GGM.length_encodeTuple'];omega)
    (by simp only [LocalRoutine.input,Bool.false_eq_true,ite_false,hq'];exact RandomNonceChallengeTape.law E T v b q hq)
    (by
      intro x hx;obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      have := BitString.length_of_mem_support_uniformList hz
      simp [fields,GGM.length_encodeTuple'];omega)
    (out E J R o)
    (by
      intro x hx a;obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hx
      have hz' := BitString.length_of_mem_support_uniformList hz
      simpa only [S,hlim,fields,←encodeTuple_cons,out,PMF.map_comp,Function.comp_def] using
        RandomNonceResponseTape.law E J n (a.take R) (EtMM.flagW o.isSome) (o.getD []) z hw
          ((List.length_take_le ..).trans ha) (by omega) hm (by omega) (he.trans he'))
    (by
      intro x hx a r hr
      have h := bounds E J v R o x hx a r hr
      dsimp [answerCap] at h;rw [h.2];simp;omega)
  have obs (u : σ) : (joint E J v R b O (0,q) ((),u)).map (fun z => (Inline.layout (m:=42+MRoutine.mTapes (padded P S)) q z.1 [],z.2.2)) =
      μ.bind (fun x => (O (0,x.1) u).bind fun (a,t) => (out E J R o x a).map (fun r => (Inline.layout q r.1 r.2,t))) := by
    simp only [joint,PMF.map_bind,PMF.map_comp,Function.comp_def]
    apply congrArg (PMF.bind μ)
    funext x
    apply congrArg _
    funext z
    apply Probability.PMF.map_congr_on_support
    intro r hr
    obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    rfl
  simp only [obs]
  exact step

end Foundations.RandomNoncePRFTape
