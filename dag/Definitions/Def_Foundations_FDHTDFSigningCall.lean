import Definitions.Def_Foundations_RSAFDHSigningCall
import Definitions.Def_Foundations_FDHTDFComponents

/-! # Native fixed-trapdoor signing for full-domain hash
The one-channel signer hashes its message under the actual private ROM and
applies the supplied inversion machine to the resulting field. The joint
law preserves previously sampled entries and both query histories. -/
namespace Foundations.FDHTDFSigningCall
open SigabaNeo Cslib ROM FDHImageProcessor
noncomputable def post (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (sk : Word) :=
  processor (i.machine TDF.Alg.invert) (TDF.paramsWord p) sk (h.outLen+(TDF.paramsWord p).length+sk.length) 0
noncomputable def signer (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (sk : Word) (T : ℕ) :=
  let Q := post h p i sk
  FDHSingleCall.machine T h.outLen 0 [T] (RSAFDHSigningCall.bare (FDHSingleCall.horizon T h.outLen 0 Q)) Q

theorem invokes (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (sk y : Word) (hy : y.length≤h.outLen) :
    (post h p i sk).run (encodeTuple [y,[]]) = TDF.invert p i sk y := by
  rw [post,law _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by simp),TDF.invert,
    Glue.out1_eq_map _ _ (by decide)]
  rfl

theorem run (h : ROM.Params) (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (sk m : Word) (T : ℕ)
    (hm : m.length=T) (valid : m.length≤h.maxInput) (s : State) (good : ROMHashImpl.Sized h s) :
    (signer h p i sk T).runWith (fun q => ROM.hash h false q.2) m s = FDHTDFComponents.sign p i h sk m s := by
  let draw := fun q : Word => PMF.pure (q,([] : Word))
  rw [signer,FDHSingleCall.law _ _ _ _ _ _ draw
    (by intro q hq;simpa [draw] using RSAFDHSigningCall.bareLaw _ q hq)
    (by intro q _ z hz;simp [draw] at hz;simp [hz]) _ _ _ hm.le (by simp [hm]),
    show draw m=PMF.pure (m,([] : Word)) from rfl,PMF.pure_bind,FDHTDFComponents.sign,
    FDHTDFComponents.digest_eq h m s valid good]
  apply Probability.PMF.bind_congr_on_support
  rintro ⟨y,u⟩ hy
  have len := (ROMHashImpl.reply_size h false m s valid good _ hy).1.le
  dsimp only at len ⊢
  rw [List.take_of_length_le len,invokes _ _ _ _ _ len]
  rfl
end Foundations.FDHTDFSigningCall
