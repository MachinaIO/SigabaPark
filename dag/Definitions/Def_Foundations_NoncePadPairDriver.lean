import Definitions.Def_Foundations_NoncePadPairJournal
import Definitions.Def_Foundations_NonceTagSecurity

/-! End-to-end pair-journal driver for the packaged Carter–Wegman nonce MAC. -/
namespace Foundations.NoncePadPairDriver
open SigabaNeo Cslib
open NoncePadPairJournal (W)
noncomputable def tag (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig)
    (F : Impl PRF.sig) (k m v : W) : W :=
  if hm : MAC.IsMsg p m then CarterWegman.wordOf f.outLen
    (NonceTagSecurity.hash p f h eps H (k.take h) ⟨m,hm⟩+NonceTagSecurity.pad f F (k.drop h) v) else []

theorem game (p : MAC.Params) (f : PRF.Params) (h : ℕ) (eps : ℚ) (H : Impl UHF.sig) (F : Impl PRF.sig)
    (A : Machine 1) :
    let m := NonceTagMachine.params p f
    let I := NonceTagMachine.system p f h eps H F
    NonceMAC.forgeExp m I A=(uniformWord m.keyLen).bind fun k =>
      ((NoncePadPairJournal.machine m A).runWith (NoncePadPairJournal.host m (tag p f h eps H F k)) [] []).map
        (fun z => MAC.Accepts z.1) := by
  let m := NonceTagMachine.params p f
  let I := NonceTagMachine.system p f h eps H F
  unfold NonceMAC.forgeExp
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have width : k.length=p.keyLen := BitString.length_of_mem_support_uniformList hk
  have sign (a v : W) (ha : NonceMAC.IsMsg m a) (hv : NonceMAC.IsNonce m v) :
      NonceMAC.sign m I k a v=PMF.pure (tag p f h eps H F k a v) := by
    have ok : MAC.IsMsg p a := ha
    rw [tag,dif_pos ok]
    exact NonceTagSecurity.tag p f h eps H F k width (⟨a,ha⟩,⟨v,hv⟩)
  apply (NoncePadPairJournal.game m I k _ sign _ A).symm
  intro a t v ha hv
  rw [NonceTagMachine.verify_law p f h eps H F k a t v width ha hv,sign a v ha hv,PMF.pure_map]

theorem cost (p : NonceMAC.Params) (A : Machine 1) :
    (NoncePadPairJournal.machine p A).cost≤4*(1+(NonceMAC.paramsWord p).length+A.cost+39)^7 := by
  simpa [NoncePadPairJournal.machine] using ThresholdOracleDriver.cost_uniform A (NonceMAC.paramsWord p) 0 1
end Foundations.NoncePadPairDriver
