import Definitions.Def_Foundations_ThresholdGapRawSetup
import Definitions.Def_Foundations_ThresholdGapRawEmbedding

/-! The selected challenge epoch after successful raw setup. The ordinary
PKE policy reconstructs the exact wire reply from its public/corrupt view.
The equality includes fresh keys and an arbitrary wire-level continuation. -/
namespace Foundations.ThresholdGapRawGame
open SigabaNeo Cslib Threshold ThresholdGapRawPause ThresholdGapRawDispatch ThresholdGapRawLedger ThresholdGapRawDrive
open ThresholdGapRawChallenge ThresholdGapRawServer ThresholdGapRawPolicy ThresholdGapRawSetup ThresholdGapGames
open GenericThresholdSig (Key iid iid_support)
open GenericThresholdDecC GenericThresholdDecC.Adaptive
open GenericThresholdDec (words sp)
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)

noncomputable def registeredGame (L : Finset (Fin p.n)) (k : Word → Run Bool) (j : ℕ) (bit : Bool) :=
  (ThresholdDec.keyGen p (implementation p b S E)).bind fun ks =>
    (splitRun p (implementation p b S E) bit
      (k (encodeTuple [ks.1,ks.2.1,encodeTuple (sharesAt p.n ks.2.2 (L.map (index p.n)))])) j
      (install (initial p L) ks)).map Prod.fst

noncomputable def adapter (D : DefaultPair p) (L : Finset (Fin p.n)) (k : Word → Run Bool) (j : ℕ) : ThresholdGapChosen.Policy p :=
  fun w => policy p b S E D (readPK w) (k (reply p L w)) j (initial p L)

theorem embedding (D : DefaultPair p) (L : Finset (Fin p.n)) (k : Word → Run Bool) (j : ℕ) (bit : Bool) :
    (ThresholdGapChosenBound.real p b S E L bit (adapter p b S E D L k j)).map Prod.fst=registeredGame p b S E L k j bit := by
  rw [registeredGame,gen p b S E,PMF.bind_map]
  unfold ThresholdGapChosenBound.real
  simp only [PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro ks hks
  obtain ⟨hl,hk⟩ := iid_support _ _ _ hks
  change play p b S E ks L bit (adapter p b S E D L k j (ThresholdGapPKEKeys.view p L ks))=_
  rw [adapter,pub_view,reply_view p L ks hl]
  exact ThresholdGapRawEmbedding.simulation p b S E ks hl hk L D bit _ j _ rfl

noncomputable def loss (D : DefaultPair p) (width : ℕ) (L : Finset (Fin p.n)) (k : Word → Run Bool) (j : ℕ) :=
  let A := adapter p b S E D L k j
  ∑ J∈ThresholdGapRosterSum.sets p.n p.t,if L⊆J then
    ThresholdGapChosenBound.charge p b S E width J L false A+ThresholdGapChosenBound.charge p b S E width J L true A else 0

theorem registered_bound (D : DefaultPair p) (l : ℕ) (L : Finset (Fin p.n)) (hL : L.card<p.t) (k : Word → Run Bool) (j : ℕ)
    (hc : PKE.Correct b E) (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) l)
    (leg : Domain p b S) (priv : SecretSharing.Secure (Z:=words) (sp p) S) :
    |(registeredGame p b S E L k j false true).toReal-(registeredGame p b S E L k j true true).toReal|≤loss p b S E D l L k j := by
  rw [←embedding p b S E D L k j false,←embedding p b S E D L k j true]
  exact ThresholdGapChosenBound.reduction p b S E l L hL _ hc width leg priv

end Foundations.ThresholdGapRawGame
