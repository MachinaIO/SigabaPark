import Definitions.Def_Foundations_SigmaStoredOrTransfer

open Classical
open Foundations
open SigabaNeo Cslib SigmaProtocol SigmaStoredOrRoute
open Foundations.SigmaStoredOrTransfer

/-- Two accepting runs on distinct challenges feed the tag-aware native extractor. -/
theorem solution (R : Relation) (p : Params) (J : Impl sig) (sound : SpecialSound R p J) (y : R.Y) (L : ℕ)
    (v : ID.Params) (I : Impl ID.sig) (vk sk : Word) (keep : Word → Word) (A : Machine 3)
    (laws : IDDirectBridge.Laws v I p.chalLen vk keep (good R p J y L)) :
    IDDirectBridge.twice v I vk sk A true ≤ IDDirectBridge.feed v p.chalLen A vk (finish R J y L) true := by
  exact Foundations.SigmaStoredOrTransfer.physical R p J sound y L v I vk sk keep A laws
