import Definitions.Def_Foundations_SigmaOrPassEvent

namespace Foundations.SigmaOrPublicForkEvent
open SigabaNeo Cslib SigmaActiveFiveInstall
private theorem project (D E : PMF (Word × ID.GameState)) (same :
    D.map (fun z => (z.1,z.2.won))=E.map (fun z => (z.1,z.2.won))) :
    D.map (fun z => z.2.won)=E.map (fun z => z.2.won) := by
  simpa only [PMF.map_comp,Function.comp_def] using congrArg (PMF.map Prod.snd) same
theorem installed (p : ID.Params) (I : Impl ID.sig) (M : Machine) (vk sk : Word)
    (A : Machine 5) (v : SigmaActiveFive.Parts) (N : ℕ) (valid : Word → Prop)
    (init : valid []) (bank : BankLaws v A.time N (IDRelayGame.replyLimit I M) (SigmaActiveFiveCap.proc A.time p I sk) valid) :
    IDDirectBridge.win p I vk sk (SigmaActiveFive.machine v N (IDRelayGame.replyLimit I M) A (false,[]))=activeWin p I vk sk A := by
  unfold IDDirectBridge.win activeWin
  apply project
  exact (active p I M vk sk A (IDClosedRewind.input p vk) v N valid init bank)
end Foundations.SigmaOrPublicForkEvent
