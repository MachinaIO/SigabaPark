import Definitions.Def_Foundations_BonehBoyenSigningDriver

/-! Instantiate the bounded journal driver with the scheme's actual
signature slots. Both equalities preserve the native forger output and all
message/signature pairs, with quota checks on repeated or malformed calls. -/
namespace Foundations.BonehBoyen.NativeSigningRelay
open SigabaNeo SigabaNeo.Lattices.Algo Cslib ShamirRoot
private theorem message (g : Group) (hq : 1<g.q) (l : ℕ) (hl : l≤g.q.log2) (q : Word) (h : q.length=l) :
    ∃ m : Fin g.q, m.val<2^l ∧ toBits l m.val=q := by
  have small : val q<2^l := h ▸ val_lt q
  exact ⟨⟨val q,small.trans_le ((Nat.pow_le_pow_right (by decide) hl).trans (Nat.log2_self_le (by omega)))⟩,small,
    by change toBits l (val q)=q;rw [←h];exact toBits_val _⟩

theorem sg (g : Group) (hv : g.curve.Valid) (hq : 1<g.q) (p : Signature.Params) (q : PRF.Params)
    (I : Impl PRF.sig) (wf : PRF.WellFormed q I) (hin : Sampler.width g.q=q.inLen)
    (hout : CurveField.W g.q≤q.outLen) (l Q N : ℕ) (hl : l≤g.q.log2)
    (width : ∀ m, Signature.IsMsg p m ↔ m.length=l) (a b : Fin g.q) (key pk : Word)
    (hk : key.length=q.keyLen) (A : Machine 1) (other : Impl Signature.sig)
    (hp : (encodeTuple [Signature.paramsWord p,pk]).length≤N) (hs : (SGMachine.keyWord g a b key).length≤N) :
    let S := SGMachine.stage g q I (Signature.paramsWord p).length l
    let input := encodeTuple [Signature.paramsWord p,pk]
    let sk := SGMachine.keyWord g a b key
    (SigningDriver.machine p l Q N S A).run (JournalPort.encoded input sk Q [])=
      (A.runWith (Signature.signOracle p (SigningSlot.install other S) (some Q) sk) input []).map SigningDriver.trace := by
  dsimp only
  rw [←AdaptiveForgery.native]
  apply SigningDriver.run _ _ _ _ _ _ _ _ hp hs width
  intro m ok
  obtain ⟨v,small,rfl⟩ := message g hq l hl m ((width m).1 ok)
  rw [SGMachine.run g hv hq q I wf hin hout _ key hk l hl a b v small,
    (SigningSlot.sg g hv hq q I wf hin hout p other key hk l hl a b v small).2,PMF.map_comp]
  rfl

theorem bb (g : Group) (hv : g.curve.Valid) (hq : 2<g.q) (p : Signature.Params) (l Q N t : ℕ)
    (hl : l≤g.q.log2) (width : ∀ m, Signature.IsMsg p m ↔ m.length=l)
    (a b : Fin g.q) (H : Pairing.BasePoint) (red : CurvePoint.reduced g.curve H) (pk : Word)
    (A : Machine 1) (other : Impl Signature.sig) (hp : (encodeTuple [Signature.paramsWord p,pk]).length≤N)
    (hs : (RandomSigner.skWord g a b H).length≤N) :
    let S := RandomSigner.stage g (Signature.paramsWord p).length l t
    let input := encodeTuple [Signature.paramsWord p,pk]
    let sk := RandomSigner.skWord g a b H
    (SigningDriver.machine p l Q N S A).run (JournalPort.encoded input sk Q [])=
      (A.runWith (Signature.signOracle p (SigningSlot.install other S) (some Q) sk) input []).map SigningDriver.trace := by
  dsimp only
  rw [←AdaptiveForgery.native]
  apply SigningDriver.run _ _ _ _ _ _ _ _ hp hs width
  intro m ok
  obtain ⟨v,small,rfl⟩ := message g (by omega) l hl m ((width m).1 ok)
  rw [RandomSigner.run g hv hq _ l t hl a b v small H red,
    (SigningSlot.bb g hv hq p other l t hl a b v small H red).2,PMF.map_comp]
  rfl
end Foundations.BonehBoyen.NativeSigningRelay
