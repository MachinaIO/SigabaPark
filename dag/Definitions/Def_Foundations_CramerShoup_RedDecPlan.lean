import Definitions.Def_Foundations_CramerShoup_RedDecDispatch

/-! # Shared decryption preparation for the three local and the AE reduction -/
namespace Foundations.CSM.DecPlan
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode QueryState DecDispatch
set_option maxRecDepth 8192
variable (C : CramerShoup.Comp)

noncomputable def dq (b : Bool) := if b then LineCall.call C else SecretCall.call C false
noncomputable def tail (b : Bool) := (machine C WitnessRoute.swap).andThenLin
  ((Carry.onFirst (DecProbe.probe C b) (nn C)).andThenLin (machine C DecDispatch.code))
noncomputable def plan (b : Bool) := (dq C b).andThenLin (tail C b)

theorem bounded_dq (b : Bool) : Bounded (fun C _ => dq C b) := by
  cases b
  · exact SecretCall.bounded false
  · exact LineCall.bounded

theorem bounded (b : Bool) : Bounded (fun C _ => plan C b) :=
  (bounded_dq b).seq (WitnessRoute.bounded_swap.seq ((bounded_carry (DecProbe.bounded b)).seq DecDispatch.bounded))

open Classical in
theorem run_tail (b : Bool) (s : Data) (q d : Word) (hs : QueryState.Fits C s) (hq : q.length < Nb C)
    (hd : d.length ≤ Sz C) (hv : s.v.length < Nb C) (hw : s.w.length < Nb C) (ht : s.tag.length < Nb C) :
    let x := encodeTuple [packet b s,q]
    (tail C b).run (encodeTuple [encodeTuple [d],x]) = PMF.pure (packetOut C b (decide (DecGate.matchesPrefix C s.v s.w s.tag q)) s q d) := by
  intro x
  have hp := QueryState.size C b s hs
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hA : (encodeTuple [encodeTuple [d],x]).length ≤ nn C := by
    simp [x,encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have hB : (encodeTuple [x,encodeTuple [d]]).length ≤ nn C := by
    simp [x,encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  let gate := decide (DecGate.matchesPrefix C s.v s.w s.tag q)
  have step : (Carry.onFirst (DecProbe.probe C b) (nn C)).run (encodeTuple [x,encodeTuple [d]]) =
      PMF.pure (encodeTuple [encodeTuple [gateWord C gate q,x],encodeTuple [d]]) := by
    rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [encodeTuple_cons] using hB),
      DecProbe.run C b s q hs hq hv hw ht,PMF.pure_map]
    simp [gateWord,gate,x,encodeTuple_cons]
  rw [tail,pureStage (WitnessRoute.swap_run C _ _ hA),pureStage step,DecDispatch.run C b gate s q d hs hq hd]

private theorem combine (M N : Machine) (x : Word) (μ : PMF Word) (f g : Word → Word)
    (hM : M.run x = μ.map f) (hN : ∀ d ∈ μ.support, N.run (f d) = PMF.pure (g d)) :
    (M.andThenLin N).run x = μ.map g := by
  rw [Machine.run_andThenLin,hM,PMF.bind_map,← PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ hN

private theorem dq_law (b : Bool) (s : Data) (t α β γ : ℕ) (r : CramerShoup.Rest) (valid : C.P.Valid)
    (ha : b = true → α < C.P.q) (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support)
    (q : Word) (hc : s.ctx = redContext C r s.v s.w) (hs : QueryState.Fits C s) (hq : q.length < Nb C)
    (h₁ : s.v = C.P.elt β) (h₂ : s.w = C.P.elt γ) (h₃ : b = true → s.line = ex C α) :
    (dq C b).run (encodeTuple [packet b s,q]) =
      (if b then CramerShoup.dqL C α r β γ q else CramerShoup.csDec C r q).map
        (fun d => encodeTuple [encodeTuple [d],encodeTuple [packet b s,q]]) := by
  cases b
  · exact SecretCall.run C false s r q t valid hr hc hs hq
  · exact LineCall.run C s t α β γ r valid (ha rfl) hr q hc hs hq h₁ h₂ (h₃ rfl)

open Classical in
theorem run (b : Bool) (s : Data) (t α β γ : ℕ) (r : CramerShoup.Rest) (valid : C.P.Valid) (ha : b = true → α < C.P.q)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support) (q : Word)
    (hc : s.ctx = redContext C r s.v s.w) (hs : QueryState.Fits C s) (hq : q.length < Nb C)
    (h₁ : s.v = C.P.elt β) (h₂ : s.w = C.P.elt γ) (h₃ : b = true → s.line = ex C α)
    (ht : s.tag.length = C.P.width) (hdom : C.pC.msgLens = C.p.msgLens) :
    let x := encodeTuple [packet b s,q]
    let μ := if b then CramerShoup.dqL C α r β γ q else CramerShoup.csDec C r q
    (plan C b).run x = μ.map (packetOut C b (decide (DecGate.matchesPrefix C s.v s.w s.tag q)) s q) := by
  intro x μ
  have hb : C.P.width < Nb C := by unfold Nb Sz; omega
  apply combine _ _ x μ (fun d => encodeTuple [encodeTuple [d],x]) _
    (dq_law C b s t α β γ r valid ha hr q hc hs hq h₁ h₂ h₃)
  intro d hd
  have hh : d.length ≤ Sz C := by
    dsimp only [μ] at hd; split at hd
    · exact (AnswerRange.line C hdom r α β γ q d hd).1
    · exact (AnswerRange.real C hdom r q d hd).1
  have hv : s.v.length < Nb C := by rw [h₁,length_elt]; exact hb
  have hw : s.w.length < Nb C := by rw [h₂,length_elt]; exact hb
  have hh' : s.tag.length < Nb C := by rw [ht]; exact hb
  exact run_tail C b s q d hs hq hh hv hw hh'

end Foundations.CSM.DecPlan
