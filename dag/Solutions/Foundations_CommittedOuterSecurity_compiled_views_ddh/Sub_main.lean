import Definitions.Def_Foundations_CommittedOuterSecurity

namespace Foundations.CommittedOuterSecurity
open Cslib Probability.PMF CommittedCircuit ConversationNativeBound CommittedOuterCoins
variable {q n m t : ℕ} [Fact q.Prime] {G V C S Ω : Type} [Fintype G] [Fintype V] [Fintype Ω]
  [AddCommGroup G] [Module (ZMod q) G] [AddCommGroup V] [Module (ZMod q) V] [DecidableEq G] [DecidableEq V]
variable {g : G} {ι : C ↪ ZMod q} (E : CommittedOuterMachines.Ops (n:=n) (m:=m) (V:=V) g ι t)
  (seed : PMF Ω) (start : Ω → First q n m V C S) (D : S → Transcript q n m G V → PMF Bool)


theorem _root_.solution (hg : Function.Bijective (fun a : ZMod q => a • g))
    (P : CommittedCompiledTest.Ports g ι (seed.map start) D t) (δ : ℝ)
    (h : ∀ i,|(game (CommittedCompiledTest.components P) (CommittedNativeReduction.bases (q:=q) g)
      (realPair (q:=q) g) i true).toReal - (game (CommittedCompiledTest.components P)
      (CommittedNativeReduction.bases (q:=q) g) (fun _ => randomPair) i true).toReal| ≤ δ) :
    let e := ((2^t%q:ℕ):ℝ)/(2:ℝ)^t
    |(experiment E seed start D false true).toReal-(experiment E seed start D true true).toReal| ≤
      ((1+m)+k n m:ℕ)*e + m*(δ+2*((2*(m-1)+CommittedTerminal.count n m:ℕ)*e)) +
      ((1+(m+m))+k n m:ℕ)*e := by
  exact security E seed start D hg P δ h

end Foundations.CommittedOuterSecurity
