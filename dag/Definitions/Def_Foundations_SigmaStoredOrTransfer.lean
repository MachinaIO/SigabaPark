import Definitions.Def_Foundations_SigmaStoredOrGood
import Definitions.Def_Foundations_SigmaOrPublicForkEvent
/-! # Tagged direct-verifier fork and native witness extraction
Two accepting runs on distinct challenges feed the tag-aware native extractor. -/
namespace Foundations.SigmaStoredOrTransfer
open SigabaNeo Cslib SigmaProtocol SigmaStoredOrRoute
open Classical in
theorem physical (R : Relation) (p : Params) (J : Impl sig) (sound : SpecialSound R p J) (y : R.Y) (L : ℕ)
    (v : ID.Params) (I : Impl ID.sig) (vk sk : Word) (keep : Word → Word) (A : Machine 3)
    (laws : IDDirectBridge.Laws v I p.chalLen vk keep (good R p J y L)) :
    IDDirectBridge.twice v I vk sk A true ≤ IDDirectBridge.feed v p.chalLen A vk (finish R J y L) true := by
  exact IDDirectBridge.transfer v I vk sk p.chalLen keep (good R p J y L) laws A (finish R J y L) (accept R p J sound y L)
end Foundations.SigmaStoredOrTransfer
