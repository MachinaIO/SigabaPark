import Definitions.Def_Foundations_SigmaOrPublicForkEvent

namespace Foundations.SigmaOrPublicForkEvent
open SigabaNeo Cslib SigmaActiveFiveInstall

theorem _root_.solution (p : ID.Params) (I : Impl ID.sig) (vk sk : Word) (ℓ : ℕ) (keep : Word → Word)
    (good : Word → Word → Word → Prop) (verifier : IDDirectBridge.Laws p I ℓ vk keep good)
    (a : SigmaOrRawPlanted.Args) (M : Machine) (cap : a.reply=IDRelayGame.replyLimit I M)
    (valid : Word → Prop) (init : valid []) (bank : BankLaws (SigmaOrRawInstall.parts (SigmaOrRawGuardedInstall.config a))
      a.A.time a.bank (IDRelayGame.replyLimit I M) (SigmaActiveFiveCap.proc a.A.time p I sk) valid) :
    let ε := (activeWin p I vk sk a.A true).toReal
    ε^2-ε/2^ℓ≤(IDDirectBridge.feed p ℓ (SigmaOrRawGuardedInstall.machine a) vk (observe good) true).toReal := by
  apply Foundations.SigmaOrPublicForkEvent.physical <;> assumption

end Foundations.SigmaOrPublicForkEvent
