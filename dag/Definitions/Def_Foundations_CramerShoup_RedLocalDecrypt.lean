import Definitions.Def_Foundations_CramerShoup_RedDecPlan
import Definitions.Def_Foundations_CramerShoup_RedDecFinish

/-! # Complete decryption machine for a local challenge key -/
namespace Foundations.CSM.LocalDecrypt
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState DecDispatch
variable (C : CramerShoup.Comp)

noncomputable def finish (b : Bool) := (machine C (DecFinish.localArgs b)).andThenLin
  ((Carry.onFirst (decDem C) (nn C)).andThenLin (machine C (DecFinish.finish true)))
noncomputable def body (b : Bool) := (DecPlan.plan C b).andThenLin (finish C b)

theorem bounded_dem : Bounded (fun C _ => decDem C) :=
  (bounded_route decCipher decCipher_weight).seq (bounded_answerCall.seq (bounded_route decFinish decFinish_weight))

theorem bounded (b : Bool) : Bounded (fun C _ => body C b) :=
  (DecPlan.bounded b).seq ((DecFinish.bounded_local b).seq ((bounded_carry bounded_dem).seq (DecFinish.bounded_finish true)))

theorem lengths (s : Data) (q d : Word) (gate : Bool) (hd : d.length ≤ Sz C) :
    (request C gate (seen s q) q).length ≤ Sz C ∧
    (action gate (seen s q)).length ≤ 1 ∧ (fallback (seen s q) d).length ≤ Sz C := by
  have h := (raw_lengths C q).2.2
  have hc : C.ctLen ≤ Sz C := by unfold Sz; omega
  constructor
  · unfold request; split
    · exact h.trans hc
    · simp
  constructor
  · unfold action; split <;> simp
  · unfold fallback; split <;> simp_all

noncomputable def law (gate : Bool) (s : Data) (q d : Word) :=
  let r := seen s q
  let req := request C gate r q
  (AE.dec C.pC C.e s.key req).map (fun w => if action gate r = [] then fallback r d else AE.decAnswerIn C.pC w)

private theorem collect {V : Type} (M N : Machine) (x : Word) (μ : PMF V) (f g : V → Word)
    (h : M.run x = μ.map f) (post : ∀ v, N.run (f v) = PMF.pure (g v)) :
    (M.andThenLin N).run x = μ.map g := by
  rw [Machine.run_andThenLin,h,PMF.bind_map,← PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ (fun v _ => post v)

private theorem sequence (M N : Machine) (x : Word) (μ : PMF Word) (f : Word → Word) (g : Word → PMF Word)
    (emit : Word → Word) (h : M.run x = μ.map f) (post : ∀ v ∈ μ.support, N.run (f v) = (g v).map emit) :
    (M.andThenLin N).run x = (μ.bind g).map emit := by
  rw [Machine.run_andThenLin,h,PMF.bind_map,PMF.map_bind]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ post

theorem run_finish (b gate : Bool) (s : Data) (q d : Word) (hs : QueryState.Fits C s)
    (hk : s.key.length ≤ Sz C) (hd : d.length ≤ Sz C) (hdom : C.pC.msgLens = C.p.msgLens) :
    (finish C b).run (packetOut C b gate s q d) = (law C gate s q d).map fun a => encodeTuple [a,packet b s] := by
  let st := packet b s
  let req := request C gate (seen s q) q
  let tag := action gate (seen s q)
  let f := fallback (seen s q) d
  let arg := encodeTuple [s.key,req,[true]]
  have ⟨hr,ht,hf⟩ := lengths C s q d gate hd
  change req.length ≤ Sz C at hr
  change tag.length ≤ 1 at ht
  change f.length ≤ Sz C at hf
  have hp : 1 ≤ Sz C := by unfold Sz; omega
  have hb := QueryState.size C b s hs
  change st.length ≤ 600*Sz C at hb
  have hA : arg.length ≤ 9*Sz C := by simp [arg,encodeTuple_cons,encodeTuple_nil]; omega
  have hI : (encodeTuple [req,tag,f,st]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  have hJ : (encodeTuple [arg,tag,f,st]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  have dem : (decDem C).run arg = (AE.dec C.pC C.e s.key req).map (fun p => encodeTuple [AE.decAnswerIn C.pC p]) := by
    simpa only [ite_true] using run_decDem C s.key req true hk hr
  have runD : (Carry.onFirst (decDem C) (nn C)).run (encodeTuple [arg,tag,f,st]) =
      (AE.dec C.pC C.e s.key req).map (fun p => encodeTuple [encodeTuple [AE.decAnswerIn C.pC p],tag,f,st]) := by
    rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using hJ),dem,PMF.map_comp]; rfl
  unfold finish packetOut
  rw [pureStage (DecFinish.local_run C b s req tag f hs hI (by change arg.length ≤ nn C; unfold nn Nb; omega)),
    law,PMF.map_comp]
  apply collect _ _ _ _ _ _ runD
  intro w
  have ha := (AnswerRange.symmetric C hdom w).1
  have cap : (encodeTuple [DecFinish.box true (AE.decAnswerIn C.pC w),tag,f,st]).length ≤ nn C := by
    simp [DecFinish.box,encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  simpa only [tag,f,st,DecFinish.box,ite_true,Function.comp_apply] using DecFinish.finish_run C true (AE.decAnswerIn C.pC w) tag f st cap

open Classical in
noncomputable def gate (s : Data) (q : Word) := decide (DecGate.matchesPrefix C s.v s.w s.tag q)

structure Setup (b : Bool) (s : Data) (t α β γ : ℕ) (r : CramerShoup.Rest) : Prop where
  valid : C.P.Valid
  alpha : b = true → α < C.P.q
  sampled : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support
  context : s.ctx = redContext C r s.v s.w
  fits : QueryState.Fits C s
  v : s.v = C.P.elt β
  w : s.w = C.P.elt γ
  line : b = true → s.line = ex C α
  tag : s.tag.length = C.P.width
  domains : C.pC.msgLens = C.p.msgLens

noncomputable def localLaw (b : Bool) (α β γ : ℕ) (r : CramerShoup.Rest) (q : Word) :=
  if b then CramerShoup.dqL C α r β γ q else CramerShoup.csDec C r q

theorem range (b : Bool) (α β γ : ℕ) (r : CramerShoup.Rest) (q d : Word)
    (h : d ∈ (localLaw C b α β γ r q).support) (hdom : C.pC.msgLens = C.p.msgLens) : AnswerRange.Good C d := by
  cases b
  · exact AnswerRange.real C hdom r q d h
  · exact AnswerRange.line C hdom r α β γ q d h

theorem run (b : Bool) (s : Data) (t α β γ : ℕ) (r : CramerShoup.Rest) (H : Setup C b s t α β γ r)
    (q : Word) (hq : q.length < Nb C) (hk : s.key.length ≤ Sz C) :
    (body C b).run (encodeTuple [packet b s,q]) =
      ((localLaw C b α β γ r q).bind (law C (gate C s q) s q)).map (fun a => encodeTuple [a,packet b s]) := by
  have hd := DecPlan.run C b s t α β γ r H.valid H.alpha H.sampled q H.context H.fits hq H.v H.w H.line H.tag H.domains
  apply sequence _ _ _ (localLaw C b α β γ r q) (packetOut C b (gate C s q) s q)
    (law C (gate C s q) s q) _ hd
  intro d h
  simpa only [gate,Function.comp_apply] using run_finish C b (gate C s q) s q d H.fits hk (range C b α β γ r q d h H.domains).1 H.domains

end Foundations.CSM.LocalDecrypt
