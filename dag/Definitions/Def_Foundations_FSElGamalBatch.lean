import Definitions.Def_Foundations_FiatShamirROMSchnorr

/-! # Decryption from Schnorr forks in the signed ElGamal ROM reduction
For each accepting fork the concrete Schnorr extractor supplies the exponent of the
first ciphertext component. Reversing the Diffie–Hellman computation yields exactly
the ordinary batch decryption, including on repeated ciphertexts and the empty batch. -/
namespace Foundations.FSElGamalBatch
open SigabaNeo Cslib ROM SigmaProtocol DLog SchnorrM.SchnorrImpl
open SigabaNeo.Lattices.Algo

structure Fork (P : ZpParams) where
  v : Schnorr.Stmt P
  e : ZMod P.p
  t : Word
  c : Word
  z : Word
  d : Word
  w : Word

def Valid (P : ZpParams) (p : SigmaProtocol.Params) (coins : ℕ) (f : Fork P) :=
  IsChal p f.c ∧ IsChal p f.d ∧ f.c ≠ f.d ∧
    Accepting (R := Schnorr.rel P) p (impl P p coins) f.v f.t f.c f.z ∧
    Accepting (R := Schnorr.rel P) p (impl P p coins) f.v f.t f.d f.w

noncomputable def recover (P : ZpParams) (p : SigmaProtocol.Params) (coins : ℕ) (u : ZMod P.p)
    (f : Fork P) : PMF (ZMod P.p) :=
  (extract (R := Schnorr.rel P) p (impl P p coins) f.v f.t f.c f.z f.d f.w).map fun x =>
    f.e * (u ^ val x)⁻¹

def decrypt (P : ZpParams) (secret : ℕ) (f : Fork P) := f.e * ((f.v.val : ZMod P.p)^secret)⁻¹

theorem one (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ)
    (hc : 2^p.chalLen ≤ P.q) (secret : ℕ) (f : Fork P) (valid : Valid P p coins f) :
    recover P p coins (Schnorr.gen P ^ secret) f = PMF.pure (decrypt P secret f) := by
  obtain ⟨h1,h2,ne,a,b⟩ := valid
  have ss := Schnorr.specialSound_of_laws hv hc (laws p coins hv hc)
  rw [recover, ← PMF.bind_pure_comp]
  refine (Schnorr.bind_congr_on_support _ (g := fun _ => PMF.pure (decrypt P secret f)) ?_).trans (PMF.bind_const ..)
  intro w hw
  obtain ⟨x,rfl,hx⟩ := ss f.v f.t f.c f.z f.d f.w h1 h2 ne a b w hw
  change PMF.pure (f.e * ((Schnorr.gen P ^ secret) ^ val (Schnorr.sc P x.val))⁻¹) = _
  have hq := hv.2.1.pos
  have hxq := x.isLt
  change x.val < P.q-1+1 at hxq
  rw [val_sc hv (by omega : x.val < P.q)]
  simp [decrypt,Schnorr.rel_cast hx,← pow_mul,Nat.mul_comm]

noncomputable def batch (P : ZpParams) (p : SigmaProtocol.Params) (coins : ℕ) (u : ZMod P.p) :
    List (Fork P) → PMF (List (ZMod P.p))
  | [] => PMF.pure []
  | f::fs => (recover P p coins u f).bind fun m => (batch P p coins u fs).map (m :: ·)

/-- Given a paired accepting transcript for every ciphertext, executing the committed Schnorr
extractor for each slot yields the complete decryption list with probability one. -/
theorem correct (P : ZpParams) (hv : P.Valid) (p : SigmaProtocol.Params) (coins : ℕ)
    (hc : 2^p.chalLen ≤ P.q) (secret : ℕ) (fs : List (Fork P))
    (valid : ∀ f ∈ fs, Valid P p coins f) :
    batch P p coins (Schnorr.gen P ^ secret) fs = PMF.pure (fs.map (decrypt P secret)) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [batch,one P hv p coins hc secret f (valid f (by simp)),PMF.pure_bind,
      ih (fun x hx => valid x (by simp [hx])),PMF.pure_map]
    rfl

end Foundations.FSElGamalBatch
