import Definitions.Def_Foundations_HashComposeUHF

open Foundations SigabaNeo Cslib Foundations.EncodedPRF Foundations.HashComposeTrace Foundations.HashPairBudget Foundations.HashComposeUHF

theorem solution {M Y : Type} [Fintype M] [DecidableEq M] [Fintype Y] [Nonempty Y]
    (p : UHF.Params) (I : Impl UHF.sig) (secure : UHF.ComputationalUHF p I)
    (e : M ↪ List Bool) (valid : ∀ m, UHF.IsMsg p.msgLens (e m)) (a : Tree M Y)
    (F : PMF (Relay.WordLe (I.machine UHF.Alg.hash).time → Y))
    (Q : ℕ) (depth : ∀ f, (record f a).2.length ≤ Q) :
    let μ := uniformWord p.keyLen
    let h := fun k m => digest p I k (e m)
    let win := fun G => prob (μ.bind fun k => PMF.map (fun g => (transcript (g ∘ h k) a).1) G) (·=true)
    let ideal := prob ((Probability.PMF.uniformOfFintype (M → Y)).map fun f => (transcript f a).1) (·=true)
    let U := Probability.PMF.uniformOfFintype (Relay.WordLe (I.machine UHF.Alg.hash).time → Y)
    |win F - ideal| ≤ |win F - win U| + (Q.choose 2 : ℝ)*(budget p/(2:ℝ)^p.secBits) := by
  exact compose p I secure e valid a F Q depth
