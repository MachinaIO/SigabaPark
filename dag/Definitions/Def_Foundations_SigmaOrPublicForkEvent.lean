import Definitions.Def_Foundations_SigmaOrFixedFork

namespace Foundations.SigmaOrPublicForkEvent
open SigabaNeo Cslib SigmaActiveFiveInstall
attribute [local irreducible] IDDirectBridge.feed activeWin SigmaActiveFive.machine
private theorem compiled (a : SigmaOrRawPlanted.Args) (r : ℕ) (e : a.reply=r) :
    SigmaOrRawGuardedInstall.machine a=SigmaActiveFive.machine (SigmaOrRawInstall.parts (SigmaOrRawGuardedInstall.config a))
      a.bank r a.A (false,[]) := by
  subst r
  rfl
private theorem transfer (score : ℝ) (D : Machine 3 → ℝ) (A B : Machine 3)
    (eq : A=B) (bound : score≤D B) : score≤D A := eq.symm ▸ bound
theorem physical (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (ℓ : ℕ) (keep : Word → Word)
    (good : Word → Word → Word → Prop) (verifier : IDDirectBridge.Laws p I ℓ vk keep good)
    (a : SigmaOrRawPlanted.Args) (M : Machine) (cap : a.reply=IDRelayGame.replyLimit I M)
    (valid : Word → Prop) (init : valid []) (bank : BankLaws (SigmaOrRawInstall.parts (SigmaOrRawGuardedInstall.config a))
      a.A.time a.bank (IDRelayGame.replyLimit I M) (SigmaActiveFiveCap.proc a.A.time p I sk) valid) :
    let ε := (activeWin p I vk sk a.A true).toReal
    ε^2-ε/2^ℓ≤(IDDirectBridge.feed p ℓ (SigmaOrRawGuardedInstall.machine a) vk (observe good) true).toReal := by
  let v := SigmaOrRawInstall.parts (SigmaOrRawGuardedInstall.config a)
  let D := fun B : Machine 3 => (IDDirectBridge.feed p ℓ B vk (observe good) true).toReal
  let ε := (activeWin p I vk sk a.A true).toReal
  exact transfer (ε^2-ε/2^ℓ) D (SigmaOrRawGuardedInstall.machine a)
    (SigmaActiveFive.machine v a.bank (IDRelayGame.replyLimit I M) a.A (false,[]))
    (compiled a _ cap) (fixed p I vk sk ℓ keep good verifier a.A v a.bank M valid init bank)
end Foundations.SigmaOrPublicForkEvent
