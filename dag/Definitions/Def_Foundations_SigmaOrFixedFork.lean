import Definitions.Def_Foundations_SigmaOrInstalledWin

namespace Foundations.SigmaOrPublicForkEvent
open SigabaNeo Cslib SigmaActiveFiveInstall
attribute [local irreducible] IDDirectBridge.win IDDirectBridge.feed activeWin SigmaActiveFive.machine
private theorem relay (D E : PMF Bool) (t : ℝ) (ℓ : ℕ) (eq : D=E)
    (h : (D true).toReal^2-(D true).toReal/2^ℓ≤t) :
    (E true).toReal^2-(E true).toReal/2^ℓ≤t := eq ▸ h
theorem fixed (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (ℓ : ℕ) (keep : Word → Word)
    (good : Word → Word → Word → Prop) (verifier : IDDirectBridge.Laws p I ℓ vk keep good)
    (A : Machine 5) (v : SigmaActiveFive.Parts) (N : ℕ) (M : Machine)
    (valid : Word → Prop) (init : valid []) (bank : BankLaws v A.time N (IDRelayGame.replyLimit I M) (SigmaActiveFiveCap.proc A.time p I sk) valid) :
    let ε := (activeWin p I vk sk A true).toReal
    ε^2-ε/2^ℓ≤(IDDirectBridge.feed p ℓ (SigmaActiveFive.machine v N (IDRelayGame.replyLimit I M) A (false,[])) vk (observe good) true).toReal := by
  let B := SigmaActiveFive.machine v N (IDRelayGame.replyLimit I M) A (false,[])
  exact relay (IDDirectBridge.win p I vk sk B) (activeWin p I vk sk A)
    (IDDirectBridge.feed p ℓ B vk (observe good) true).toReal ℓ
    (installed p I M vk sk A v N valid init bank) (direct p I vk sk ℓ keep good verifier B)
end Foundations.SigmaOrPublicForkEvent
