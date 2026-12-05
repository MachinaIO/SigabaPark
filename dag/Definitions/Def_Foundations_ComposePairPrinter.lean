import Definitions.Def_Foundations_KeyedMachineCompose
import Definitions.Def_Foundations_HashComposeUHF

/-! # The pair-adversary bound for hash-then-PRF

Boneh–Shoup Theorem 7.7, equation (7.19), p. 262. A fixed-width uniform
key indexes the actual UHF implementation. The nonuniform pair adversary
prints two encoded messages. Maximizing over message pairs only selects the
two literals in this fixed program template. Its description and clock are
bounded uniformly in the message lengths. -/
namespace Foundations.ComposePairPrinter
open SigabaNeo Cslib HashComposeMachineView HashComposeMachineSwitch
abbrev Key (p : UHF.Params) := Fin p.keyLen → Bool
noncomputable def family {M : Type} (p : UHF.Params) (I : Impl UHF.sig)
    (m : M ↪ List Bool) (k : Key p) (a : M) :=
  HashComposeUHF.digest p I (PRF.funWord k) (m a)

noncomputable def rate {M : Type} (p : UHF.Params) (I : Impl UHF.sig)
    (m : M ↪ List Bool) (z : M × M) :=
  prob (UHF.uhfExp p I (HashPairBudget.printer p (m z.1) (m z.2))) (·=true)

theorem pair {M : Type} (p : UHF.Params) (I : Impl UHF.sig) (m : M ↪ List Bool)
    (valid : ∀ a, UHF.IsMsg p.msgLens (m a)) (a b : M) (hne : a≠b) :
    prob (Probability.PMF.uniformOfFintype (Key p)) (fun k => family p I m k a=family p I m k b)
      = rate p I m (a,b) := by
  classical
  have hd : decodeArgs 2 (encodeTuple [m a,m b]) = some [m a,m b] := PRFMAC.TapeRed.decodeArgs_encodeTuple [m a,m b]
  have hv : UHF.IsMsg p.msgLens (m a) ∧ UHF.IsMsg p.msgLens (m b) ∧ m a≠m b :=
    ⟨valid a,valid b,fun h => hne (m.injective h)⟩
  change _ = prob (UHF.uhfExp p I (HashPairBudget.printer p (m a) (m b))) (·=true)
  unfold UHF.uhfExp
  simp only [HashPairBudget.printer_run,PMF.pure_bind,UHF.uhfWins,hd,if_pos hv,
    HashPairBudget.hash_eq,PMF.pure_map,PMF.bind_pure_comp]
  unfold prob
  change _ = ((((Probability.PMF.uniformOfFintype (Key p)).map PRF.funWord).map _).toOuterMeasure _).toReal
  rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  simp [Set.preimage,family,HashComposeUHF.digest]

end Foundations.ComposePairPrinter
