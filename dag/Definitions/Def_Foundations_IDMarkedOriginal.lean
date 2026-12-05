import Definitions.Def_Foundations_IDHonestReply
import Definitions.Def_Foundations_IDMarkedClient
import Definitions.Def_Foundations_CramerShoup_Kit
/-! # The physical marked verifier in the original honest identification experiment
The limit is computed from the three honest transcript algorithm clocks.
The coupling projects the selected slot's complete verifier state. -/
namespace Foundations.IDMarkedOriginal
open SigabaNeo Cslib IDMarkedResume IDMarkedFamily IDRepeatedHost
private theorem equal {r h : ℕ} (j : Fin r) (g : W → W → W → Prop) (p : ID.Params) (I : Impl ID.sig)
    (vk sk : W) (A : Machine 4) (x : W) (s : IDSessionResume.State r h) :
    let O := ordinary p I vk sk
    A.runWith (IDMarkedResume.host j g O) x (s,{})=
      A.runWith (IDMarkedResume.host j g (IDMarkedClient.clipped (IDHonestReply.limit I) O)) x (s,{}) := by
  let O := ordinary p I vk sk
  apply CSKit.runWith_congr_inv _ _ (fun v => IDHonestReply.Inv v.2) _ (A.machine.runOracle A.time x) (s,({} : ID.GameState)) (by exact ⟨rfl,by change 0≤1;decide⟩)
  intro v hs q
  have hh (a : Fin 4 × W) : IDMarkedClient.clipped (IDHonestReply.limit I) O a v.2=O a v.2 := by
    change (O a v.2).map _=O a v.2
    conv_rhs => rw [←PMF.map_id (O a v.2)]
    apply Probability.PMF.map_congr_on_support
    intro y hy
    rw [List.take_of_length_le (IDHonestReply.step p I vk sk a v.2 hs y hy).2];rfl
  unfold IDMarkedResume.host
  split
  · refine ⟨rfl,?_⟩
    intro y hy;obtain ⟨c,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy;exact hs
  · refine ⟨by rw [hh],?_⟩
    intro y hy;obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
    exact (IDHonestReply.step p I vk sk _ v.2 hs b hb).1
theorem original (k : IDNormalizedPorts.Config) (j : Fin k.r) (A : Machine 4) (time : A.time≤k.T) (vk sk : W)
    (key : vk.length≤k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (x : W) :
    (IDMarkedClient.machine ⟨k,j,IDHonestReply.limit k.I⟩ A vk).runWith (ordinary k.p k.I vk sk) x {}=
      (A.runWith (IDRepeatedHost.host k.p k.I vk sk) x (initial k.r)).map (fun a => (a.1,a.2.2 j)) := by
  let t := IDSessionResume.initial k.r k.h []
  let O := ordinary k.p k.I vk sk
  let B := IDMarkedClient.clipped (IDHonestReply.limit k.I) O
  have proj : IDMarkedCoupling.project keep j (t,({} : ID.GameState))=mark j (initial k.r) := rfl
  have swap : A.runWith (publicHost B j k.p k.I vk) x (mark j (initial k.r))=
      A.runWith (publicHost O j k.p k.I vk) x (mark j (initial k.r)) := by
    rw [←proj,IDMarkedCoupling.run keep j k.p k.I vk g law B,IDMarkedCoupling.run keep j k.p k.I vk g law O]
    rw [←equal j g k.p k.I vk sk A x t]
  have main := IDMarkedClient.capped ⟨k,j,IDHonestReply.limit k.I⟩ A time vk key keep g law O x {}
  change _=(A.runWith (publicHost B j k.p k.I vk) x (IDMarkedCoupling.project keep j (t,{}))).map _ at main
  rw [main,proj,swap,public_coupling,PMF.map_comp];rfl
end Foundations.IDMarkedOriginal
