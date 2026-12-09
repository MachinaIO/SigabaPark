import Definitions.Def_Foundations_IDNativeGame
import Definitions.Def_Foundations_IDMarkedOriginal
import Definitions.Def_Foundations_IDRepeatedGuess
/-! # Repeated identification with generated keys and honest transcripts
The original key generator determines the key capacity. The three honest
conversation clocks bound the serialized transcript bank for every sampled key.
The marked marginal retains the verifier state as well as the adversary output. -/
namespace Foundations.IDGeneratedSessions
open SigabaNeo Cslib IDNormalizedPorts IDRepeatedHost
noncomputable def config (p : ID.Params) (I : Impl ID.sig) (r h : ℕ) (A : Machine 4) : Config :=
  ⟨p,I,r,h,A.time,A.time*(2*IDHonestReply.limit I+1),(I.machine ID.Alg.gen).time⟩
theorem fits (p : ID.Params) (I : Impl ID.sig) (k : W × W) (hk : k∈(ID.gen p I).support) :
    k.1.length≤(I.machine ID.Alg.gen).time := by
  obtain ⟨out,hm,rfl⟩ := (PMF.mem_support_map_iff ..).mp hk
  exact ElGamalR.length_out1_le I ID.Alg.gen (ID.paramsWord p) [] _ ((PMF.mem_support_map_iff ..).mpr ⟨out,hm,rfl⟩)
theorem normalized (p : ID.Params) (I : Impl ID.sig) (r h : ℕ) (A : Machine 4)
    (keep : W → W → W) (g : W → W → W → W → Prop)
    (laws : ∀ k∈(ID.gen p I).support,IDDirectBridge.Laws p I h k.1 (keep k.1) (g k.1)) :
    let cfg := config p I r h A
    (real r p I A).map (fun a => (winner a.2.2).isSome) =
      (ID.gen p I).bind (fun k => (IDNativeGame.views cfg A k.1 k.2).bind (fun ts =>
        ((IDNamedClient.machine cfg A k.1 ts).runWith (IDSessionKernel.encoded (IDOriginalTranscript.fresh h))
          (IDRelayGame.input p k.1) ()).map (fun a => !a.1.isEmpty))) := by
  dsimp only
  rw [real,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  exact IDNativeGame.wins (config p I r h A) A (Nat.le_refl _) k.1 k.2 (fits p I k hk)
    (Nat.le_refl _) (keep k.1) (g k.1) (laws k hk) _
theorem marked (p : ID.Params) (I : Impl ID.sig) (r h : ℕ) (A : Machine 4) (j : Fin r)
    (keep : W → W → W) (g : W → W → W → W → Prop)
    (laws : ∀ k∈(ID.gen p I).support,IDDirectBridge.Laws p I h k.1 (keep k.1) (g k.1)) :
    let cfg := config p I r h A
    (ID.gen p I).bind (fun k =>
      (IDMarkedClient.machine ⟨cfg,j,IDHonestReply.limit I⟩ A k.1).runWith (ordinary p I k.1 k.2)
        (IDRelayGame.input p k.1) {})=(real r p I A).map (fun a => (a.1,a.2.2 j)) := by
  dsimp only
  rw [real,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  exact IDMarkedOriginal.original (config p I r h A) j A (Nat.le_refl _) k.1 k.2 (fits p I k hk)
    (keep k.1) (g k.1) (laws k hk) _
end Foundations.IDGeneratedSessions
