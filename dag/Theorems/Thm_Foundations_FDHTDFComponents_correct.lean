import Definitions.Def_Foundations_FDHTDFComponents

open Foundations SigabaNeo Cslib ROM FDHTDFComponents

/-- For every generated TDF key whose sampled images have the full uniform ROM law, the FDH signing and verification component calls accept every honest signature from every well-sized shared state. The KDF component has the displayed uniform cost. -/
theorem Foundations.FDHTDFComponents.correct (p : TDF.Params) (i : SigabaNeo.Impl TDF.sig) (h : ROM.Params)
    (hc : TDF.Correct p i) (pk sk m : Word) (hk : (pk,sk) ∈ (TDF.keyGen p i).support)
    (full : (TDF.samp p i pk).bind (TDF.eval p i pk) = uniformWord h.outLen)
    (s : State) (good : ROMHashImpl.Sized h s) (valid : m.length ≤ h.maxInput) :
    ROMKDF.cost (ROMHashImpl.kdf h) = ROMHashImpl.kdfCap h + 2*h.outLen + 1298 ∧
    ∀ r ∈ (sign p i h sk m s).support, ∀ v ∈ (verify p i h pk m r.1 r.2).support, v.1 = true := by sorry
