import Definitions.Def_Foundations_GQTape
import Definitions.Def_Foundations_Impl_ElGamal

/-! # Statistical GQ conversations with bounded tapes
The honest conversation runs the actual commitment machine, saves its second
field, and calls the response machine only after receiving the challenge. The
comparison permits arbitrary randomized transcript processing and tests. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Foundations.GQView
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib GQTape RSAHashBridge NumberKit
open scoped ENNReal
noncomputable def honest (w E B s n e c : ℕ) (x : U n) :=
  let L := w+1
  ((commit w E s).M.run (encodeTuple [toBits L n,toBits E e])).bind fun first =>
    let fields := decodeTuple 2 first
    ((powStage L B).M.run (encodeTuple [toBits L n,fields[1]?.getD [],word L x,toBits B c])).map
      fun z => encodeTuple [fields[0]?.getD [],z]

theorem honest_run (w E B s n e c : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^(w+1))
    (he : e<2^E) (hc : c<2^B) (x : U n) :
    let L := w+1
    honest w E B s n e c x = (GQSample.coins L s n).map fun r =>
      encodeTuple [word L (r^e),word L (r*x^c)] := by
  simp only [honest,commit_run _ _ _ _ _ hn hw he,PMF.bind_map]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  dsimp only [Function.comp_apply]
  rw [show decodeTuple 2 (encodeTuple [word (w+1) (r^e),word (w+1) r])=_ from
    decodeTuple_encodeTuple [word (w+1) (r^e),word (w+1) r]]
  simp [pow_run _ _ _ hw r x c hc]

theorem event_close {A D : Type} {μ ν : PMF A} {δ : ℝ} (h : Dominated μ ν 1 δ) (hδ : 0≤δ)
    (k : A → PMF D) (event : Set D) :
    |((μ.bind k).toOuterMeasure event).toReal - ((ν.bind k).toOuterMeasure event).toReal| ≤ δ := by
  have fin (ρ : PMF D) (E : Set D) := ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one ρ E)
  have bound (E : Set D) :
      ((μ.bind k).toOuterMeasure E).toReal ≤ ((ν.bind k).toOuterMeasure E).toReal+δ := by
    have hh := tsum_mul_le_of_dominated h (fun a => (k a).toOuterMeasure E) (fun _ => ElGamal.outer_le_one _ _)
    rw [ENNReal.ofReal_one,one_mul,←PMF.toOuterMeasure_bind_apply,←PMF.toOuterMeasure_bind_apply] at hh
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin _ _,ENNReal.ofReal_ne_top⟩) hh
    rwa [ENNReal.toReal_add (fin _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ] at ht
  have comp (ρ : PMF D) : (ρ.toOuterMeasure event).toReal+(ρ.toOuterMeasure eventᶜ).toReal=1 := by
    rw [←ENNReal.toReal_add (fin _ _) (fin _ _),ElGamal.outer_add_compl,ENNReal.toReal_one]
  rw [abs_le]
  constructor <;> linarith [bound event,bound eventᶜ,comp (μ.bind k),comp (ν.bind k)]

theorem special_hvzk {D : Type} (p q w E B s e c : ℕ) [NeZero (p*q)] (hp : p.Prime) (hq : q.Prime)
    (hd : p≠q) (hw : p*q<2^(w+1)) (tight : 2^(w+1)≤2*(p*q))
    (he : e<2^E) (hc : c<2^B) (x : U (p*q)) (test : List Bool → PMF D) (event : Set D) :
    let L := w+1
    let simulated := (simulate w E B s).M.run (encodeTuple [toBits L (p*q),toBits E e,word L (x^e),toBits B c])
    |(((honest w E B s (p*q) e c x).bind test).toOuterMeasure event).toReal -
      ((simulated.bind test).toOuterMeasure event).toReal| ≤ 2*(1/2:ℝ)^s := by
  let n := p*q
  let L := w+1
  have hn : 1<p*q := by nlinarith [hp.two_le,hq.two_le]
  let H := fun r : U n => encodeTuple [word L (r^e),word L (r*x^c)]
  let S := fun z : U n => encodeTuple [word L (z^e/(x^e)^c),word L z]
  let ideal := Probability.PMF.uniformOfFintype (U n)
  have exactLaw : ideal.map S=ideal.map H := by
    have h := PreimageSigma.simulate (PreimageSigma.power (ZMod n)ˣ e) x c
    simpa [ideal,S,H,PMF.map_comp,Function.comp_def,PreimageSigma.simPair,PreimageSigma.response,PreimageSigma.power] using congrArg
      (PMF.map (fun v : U n × U n => encodeTuple [word L v.1,word L v.2])) h
  have dom := GQSample.sampling_error p q L s hp hq hd hw tight
  have a := event_close (RSATDF.dominated_map dom H) (by positivity) test event
  have b := event_close (RSATDF.dominated_map dom S) (by positivity) test event
  change |(((honest w E B s n e c x).bind test).toOuterMeasure event).toReal - _| ≤ _
  rw [honest_run _ _ _ _ _ _ _ hn hw he hc,simulate_run _ _ _ _ _ _ _ hn hw he hc]
  change |((((GQSample.coins L s n).map H).bind test).toOuterMeasure event).toReal -
      ((((GQSample.coins L s n).map S).bind test).toOuterMeasure event).toReal| ≤ _
  change |_-((ideal.map S).bind test |>.toOuterMeasure event).toReal| ≤ _ at b
  rw [exactLaw] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1,a.2,b.1,b.2]
end Foundations.GQView
