import Definitions.Def_Foundations_GaloisShortLane

/-! The 96-bit branch starts at low counter one. Even a zero nonce
leaves the reserved primitive input untouched throughout its complete
nonwrapping counter range. -/
set_option maxHeartbeats 1800000
namespace Foundations.GaloisReservedAddress
open SigabaNeo Cslib GaloisBlockQueries GaloisConcreteField GaloisPolynomial GaloisCounter
open GaloisHashedIV GaloisPrefixBound GaloisLaneCoupling GaloisVariableCounter
theorem lower (a : Addr) : lo (wire a)=bigEndian 32 a.2 := by
  funext i
  have eq : lo (wire a) i=wire a ⟨96+i.val,by omega⟩ := by rfl
  rw [eq,← (bigEndian 128).apply_symm_apply (wire a),bigEndian_bit,wire_val,bigEndian_bit,
    Nat.mul_comm a.1.val,Nat.testBit_two_pow_mul_add _ a.2.isLt]
  have := i.isLt
  simp [show 128-1-(96+i.val)<32 by omega,show 128-1-(96+i.val)=32-1-i.val by omega] <;> omega
theorem zero_low : lo zeroBits=bigEndian 32 0 := by
  funext i
  rw [bigEndian_bit];simp [lo,zeroBits,coordinates]
theorem low_offset (x : Bits) (j : ℕ) : lo (offset x j)=bigEndian 32 ((bigEndian 32).symm (lo x)+low j) := by
  simp [lo,offset]
theorem nonzero (j : ℕ) (hj : j+1<2^32) : (1 : Counter)+low j≠0 := by
  intro bad
  have eq := congrArg Fin.val bad
  rw [Fin.val_add,Fin.val_one,Fin.val_zero] at eq
  change (1 + j % 2^32) % 2^32=0 at eq
  rw [Nat.mod_eq_of_lt (a:=j) (by omega),Nat.mod_eq_of_lt (by omega)] at eq
  omega

theorem nonzero_offset (v : NonceBytes) (hv : v.val.length=12) (h : R) (j : ℕ) (hj : j+1<2^32) :
    offset (initial h v) j≠zeroBits := by
  intro bad
  have key := congrArg lo bad
  rw [low_offset,initial,if_pos hv,lower,Equiv.symm_apply_apply,zero_low] at key
  exact nonzero j hj ((bigEndian 32).injective key)

theorem safe (v : NonceBytes) (hv : v.val.length=12) (h : R) (i : GaloisVariableRound.Slot) :
    GaloisVariableRound.position (initial h v) i≠zeroBits := by
  cases i with
  | none =>
    simpa only [start,GaloisVariableRound.position] using nonzero_offset v hv h 0 (by decide)
  | some i =>
    apply nonzero_offset
    · exact hv
    · have bound : i.val<2^32-2 := i.isLt
      omega

theorem update (t u : ℕ) (hw : t+u=128) (v : NonceBytes) (h : R) (p : GaloisAdaptiveDomains.Packet)
    (f : Bits → R) (a : R) (ok : v.val.length=12 ∨ locus h v≠hi zeroBits) :
    GaloisVariableRound.answer t u hw h (initial h v) p (Function.update f zeroBits a)=
    GaloisVariableRound.answer t u hw h (initial h v) p f := by
  have ne (i : GaloisVariableRound.Slot) : GaloisVariableRound.position (initial h v) i≠zeroBits := by
    rcases ok with hv|hv
    · exact safe v hv h i
    · intro bad
      exact hv ((stable _ i).symm.trans (congrArg hi bad))
  have eq : Function.update f zeroBits a ∘ GaloisVariableRound.position (initial h v) =
      f ∘ GaloisVariableRound.position (initial h v) := by
    funext i; exact Function.update_of_ne (ne i) _ _
  simp only [GaloisVariableRound.answer,eq]
end Foundations.GaloisReservedAddress
