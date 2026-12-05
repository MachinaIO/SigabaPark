import Definitions.Def_Foundations_FixedScheduleMachine
import Definitions.Def_Foundations_Signature
import Definitions.Def_Foundations_Impl_ElGamal

/-! A fixed tape machine prints the empty message and its empty signature,
making zero oracle queries. Every correct implementation whose empty support
signs that message with the empty tuple loses the native one-time game. -/
namespace Foundations.GeneralLamport.EmptyMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
abbrev W := List Bool
noncomputable def attacker : Machine 1 :=
  FixedScheduleMachine.scan [] 0 (GlueP.wordMP (encodeTuple [[],[]]))

theorem run {S : Type} (O : Fin 1 × W → StateT S PMF W) (x : W) (s : S) :
    attacker.runWith O x s = PMF.pure (encodeTuple [[],[]],s) := by
  rw [attacker,FixedScheduleMachine.scan_run,FixedScheduleMachine.answers,PMF.pure_bind,GlueP.run_wordMP,PMF.pure_map]

theorem success (p : Signature.Params) (I : Impl Signature.sig) (hm : Signature.IsMsg p [])
    (hc : Signature.Correct p I)
    (hs : ∀ k ∈ (Signature.keyGen p I).support, Signature.sign p I k.2 [] = PMF.pure []) :
    prob (Signature.forgeExp p I (some 1) attacker) (Signature.Wins p) = 1 := by
  have e : Signature.forgeExp p I (some 1) attacker = PMF.pure (some ([],[]),[],[true]) := by
    unfold Signature.forgeExp
    refine Eq.trans ?_ (PMF.bind_const (Signature.keyGen p I) (PMF.pure (some ([],[]),[],[true])))
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    have hv := hc k hk [] hm
    rw [Signature.verifyLaw,hs k hk,PMF.pure_bind] at hv
    rw [run,PMF.pure_bind,show decodeArgs 2 (encodeTuple [[],[]]) = some [[],[]] from CPACipher.decodeArgs_encodeTuple [[],[]]]
    simp [ElGamal.eq_pure_of_apply_eq_one hv]
  rw [e,prob,(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (by
    intro x hx
    rw [PMF.mem_support_pure_iff] at hx
    subst x
    exact ⟨hm,rfl,by simp⟩),ENNReal.toReal_one]

theorem ceiling (p : Signature.Params) (I : Impl Signature.sig) (hm : Signature.IsMsg p [])
    (hc : Signature.Correct p I)
    (hs : ∀ k ∈ (Signature.keyGen p I).support, Signature.sign p I k.2 [] = PMF.pure [])
    (h : Signature.QTimeSecure 1 p I) : (2:ℝ)^p.secBits ≤ attacker.cost := by
  have b := h attacker
  simpa only [WinBits,success p I hm hc hs,mul_one] using b
end Foundations.GeneralLamport.EmptyMachine
