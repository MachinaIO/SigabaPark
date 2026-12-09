import Definitions.Def_Foundations_ID
import CslibFrontier.Probability.PMF.Bind

/-! # Exact replacement of the adaptive ID transcript channel

Boneh–Shoup v0.6, Theorem 19.3, p. 761. An arbitrary four-channel eavesdropper
requests fresh real transcripts until it begins impersonation. The wrapper supplies
each transcript from the given public-key simulator and forwards the remaining
operations to the direct verifier. Equality covers the entire adversary output and
final verifier state, including malformed requests.
-/
namespace Foundations.IDTranscript
open SigabaNeo
abbrev W := List Bool
noncomputable def transcript (p : ID.Params) (I : Impl ID.sig) (vk sk : W) :=
  (ID.honestRun p I vk sk).map fun r => encodeTuple [r.1.1,r.1.2.1,r.1.2.2]

noncomputable def relay (sim : W → PMF W) (vk : W)
    (direct : Fin 3 × W → StateT ID.GameState PMF W) (q : Fin 4 × W) (s : ID.GameState) :=
  if h : q.1.val=0 then
    if s.impersonating then PMF.pure ([],s) else (sim vk).map fun t => (t,s)
  else direct (⟨q.1.val-1,by have := q.1.isLt;omega⟩,q.2) s

theorem relay_eq (p : ID.Params) (I : Impl ID.sig) (sim : W → PMF W) (vk sk : W)
    (hs : sim vk=transcript p I vk sk) :
    (fun q : Fin 4 × W => ID.oracle p I ID.Attack.eavesdropping vk sk (ID.Attack.eavesdropping.channels.get q.1,q.2)) =
      relay sim vk (fun q => ID.oracle p I ID.Attack.direct vk [] (ID.Attack.direct.channels.get q.1,q.2)) := by
  funext q s
  obtain ⟨i,w⟩ := q
  fin_cases i
  · cases he : s.impersonating <;> simp [relay,ID.oracle,ID.Attack.eavesdropping,ID.Attack.channels,
      he,hs,transcript,PMF.map_comp,Function.comp_def]
  · rfl
  · rfl
  · rfl

noncomputable def simulated (p : ID.Params) (I : Impl ID.sig) (sim : W → PMF W) (A : Machine 4) :=
  ((ID.gen p I).map Prod.fst).bind fun vk => A.runWith
    (relay sim vk (fun q => ID.oracle p I ID.Attack.direct vk [] (ID.Attack.direct.channels.get q.1,q.2)))
    (encodeTuple [ID.paramsWord p,vk]) {}

theorem experiment (p : ID.Params) (I : Impl ID.sig) (sim : W → PMF W)
    (hs : ∀ k∈(ID.gen p I).support,sim k.1=transcript p I k.1 k.2) (A : Machine 4) :
    ID.exp p I ID.Attack.eavesdropping A = simulated p I sim A := by
  unfold ID.exp simulated
  rw [PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro k hk
  exact congrArg (fun O : Fin 4 × W → StateT ID.GameState PMF W =>
    A.runWith O (encodeTuple [ID.paramsWord p,k.1]) {}) (relay_eq p I sim k.1 k.2 (hs k hk))
end Foundations.IDTranscript
