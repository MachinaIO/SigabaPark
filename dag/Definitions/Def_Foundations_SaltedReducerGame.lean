import Definitions.Def_Foundations_SaltedSignatureReducer

/-! # The salted forgery reducer against the base signature challenger

The compiled adversary runs on the supplied public input, relays its legal
signing calls and maps its final word through the salted forgery extractor.
The host records exactly the underlying payload/signature pairs. -/
namespace Foundations.SaltedReducerGame
open SigabaNeo Cslib
open SaltedSignatureTape (W)
open SaltedSigningRelay (draws oracle)

noncomputable def reducer (mode : Bool) (b k : ℕ) (H : Machine) (lens : List ℕ)
    (A : Machine 1) (lim : ℕ) :=
  let P := SaltedForgeryTape.extract mode b H
  let M := SaltedForgeryTape.request mode (max b (SaltedSignatureReducer.driver A P).time) k H
  SaltedSignatureReducer.machine A M P lens lim

theorem game (p : Signature.Params) (s : Impl Signature.sig) (sk : W) (mode : Bool)
    (b k : ℕ) (H : Machine) (lens : List ℕ) (A : Machine 1) (hk : k≤b) (ht : H.time≤b)
    (input : W) (log : List (W × W)) :
    (reducer mode b k H lens A (s.machine Signature.Alg.sign).time).runWith (Signature.signOracle p s none sk) input log =
    (A.runWith (oracle p s sk mode k H lens) input log).bind fun z =>
      ((SaltedForgeryTape.extract mode b H).run z.1).map fun w => (w,z.2) := by
  let P := SaltedForgeryTape.extract mode b H
  let b' := max b (SaltedSignatureReducer.driver A P).time
  let lim := (s.machine Signature.Alg.sign).time
  let O := Signature.signOracle p s none sk
  let J := SaltedForwardMachine.joint O (draws mode k H) lens lim
  have pre (q : W) (hq : q.length≤(SaltedSignatureReducer.driver A P).time) :
      (SaltedForgeryTape.request mode b' k H).run q =
        ((draws mode k H) q).map fun z => encodeTuple [z.1,z.2] := by
    simpa [draws,PMF.map_bind,PMF.map_comp,Function.comp_def] using
      SaltedForgeryTape.requestLaw mode b' k H q (hq.trans (le_max_right ..)) (hk.trans (le_max_left ..)) (ht.trans (le_max_left ..))
  rw [reducer,SaltedSignatureReducer.composed O A _ P _ lens lim pre]
  have proj : (A.runWith J input ((),log)).map (Prod.map id Prod.snd) =
      A.runWith (oracle p s sk mode k H lens) input log := by
    apply ProbOracleComp.runWith_map_state _ _ Prod.snd
    intro q st
    by_cases hv : q.2.length∈lens
    · simp only [J,oracle,SaltedForwardMachine.joint,hv,ite_true,PMF.map_bind]
      apply Probability.PMF.bind_congr_on_support
      intro z _
      rw [PMF.map_comp]
      apply Probability.PMF.map_congr_on_support
      intro a ha
      simp [Function.comp_def,Prod.map_def,lim,List.take_of_length_le (SaltedSigningRelay.signLength p s none sk _ _ _ ha)]
    · simp [J,oracle,SaltedForwardMachine.joint,hv]
  rw [← proj,PMF.bind_map]
  change (A.runWith J input ((),log)).bind _ = (A.runWith J input ((),log)).bind _
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨w,u,l⟩ _
  dsimp only [Function.comp_apply,Prod.map,id_eq,P]

theorem candidate (mode : Bool) (b : ℕ) (H : Machine) (hash : W → W → W)
    (m sig r : W) (hm : m.length≤b) (hs : sig.length≤b) (hr : r.length≤b) (ht : H.time≤b)
    (hh : H.run (encodeTuple [m,r]) = PMF.pure (hash r m)) :
    (SaltedForgeryTape.extract mode b H).run (encodeTuple [m,encodeTuple [sig,r]]) =
      PMF.pure (encodeTuple [SaltedSignatureTape.payload mode r (hash r m),sig]) := by
  rw [SaltedForgeryTape.extractLaw _ _ _ _ _ _ hm hs hr ht,hh,PMF.pure_map]

end Foundations.SaltedReducerGame
