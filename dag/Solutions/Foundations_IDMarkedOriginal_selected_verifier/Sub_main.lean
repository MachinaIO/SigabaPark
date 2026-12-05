import Definitions.Def_Foundations_IDMarkedOriginal

open SigabaNeo Cslib Foundations Foundations.IDRepeatedHost Foundations.IDMarkedOriginal

/-- The limit is computed from the three honest transcript algorithm clocks. The coupling projects the selected slot's complete verifier state. -/
theorem solution (k : IDNormalizedPorts.Config) (j : Fin k.r) (A : Machine 4) (time : A.time≤k.T) (vk sk : W)
    (key : vk.length≤k.keySize) (keep : W → W) (g : W → W → W → Prop)
    (law : IDDirectBridge.Laws k.p k.I k.h vk keep g) (x : W) :
    (IDMarkedClient.machine ⟨k,j,IDHonestReply.limit k.I⟩ A vk).runWith (ordinary k.p k.I vk sk) x {}=
      (A.runWith (IDRepeatedHost.host k.p k.I vk sk) x (initial k.r)).map (fun a => (a.1,a.2.2 j)) := by
  exact original k j A time vk sk key keep g law x
