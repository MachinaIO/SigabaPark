import Definitions.Def_Foundations_DHSigncryptionDerive

open Foundations SigabaNeo ROM DLog DHM.DHImpl DHSigncryptionROM DHSigncryptionDerive

/-- For supported prime-field exponents, the clocked sender and receiver DH component calls followed by the ROM derivation machine return exactly the same key and ROM state in both variants. The bound charges two DH evaluations and one KDF call. -/
theorem solution (P : ZpParams) (p : KeyExchange.Params) (t : ℕ) (h : ROM.Params)
    (valid : P.Valid) (a b c : ℕ) (ha : a ∈ (NumberKit.expSampler P.q t).support)
    (hb : b ∈ (NumberKit.expSampler P.q t).support) (hc : c ∈ (NumberKit.expSampler P.q t).support)
    (enhanced : Bool) (ids idr : Word) (s : State) (good : ROMHashImpl.Sized h s)
    (cap : (coordinate (if enhanced then some (P.elt c,P.elt (c*b%P.q)) else none)
      (P.elt a) (P.elt b) (P.elt (a*b%P.q)) ids idr).length ≤ h.maxInput) :
    let x := coordinate (if enhanced then some (P.elt c,P.elt (c*b%P.q)) else none)
      (P.elt a) (P.elt b) (P.elt (a*b%P.q)) ids idr
    let kd := derive P p t h (P.elt a) (P.elt b) ids idr
    kd (st P a) (P.elt b) (if enhanced then some (P.elt c,st P c,P.elt b) else none) s =
      ROM.hash h false x s ∧
    kd (st P b) (P.elt a) (if enhanced then some (P.elt c,st P b,P.elt c) else none) s =
      ROM.hash h false x s ∧
    componentCost P p t h ≤ 2*costC*(P.width+t+p.secBits+p.corrBits+1)^4 +
      ROMHashImpl.kdfCap h + 2*h.outLen + 1298 := by
  have dh := (laws p t valid).alice2
  cases enhanced <;>
    simp [derive,power,dh a ha b hb,dh b hb a ha,dh c hc b hb,dh b hb c hc,
      Nat.mul_comm b a,Nat.mul_comm b c] at cap ⊢ <;>
    exact ⟨keyLaw _ _ cap _ good,costBound P p t h⟩
