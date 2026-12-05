import Definitions.Def_Foundations_DHSigncryptionROM
import Definitions.Def_Foundations_DH_Machines

/-! # DH signcryption derivation using the modular-exponentiation and ROM machines

Boneh–Shoup, pp. 560–564. Evaluate the static DH secret and optionally an ephemeral
DH secret with the compiled prime-field DH machine. The last machine hashes the
framed fields in the book's order. The component cost counts a worst case of two
group computations and one ROM derivation. Tuple assembly and symmetric encryption
are outside this component bound. -/
namespace Foundations.DHSigncryptionDerive
open SigabaNeo ROM DLog DHM.DHImpl DHSigncryptionROM

variable (P : ZpParams) (p : KeyExchange.Params) (t : ℕ) (h : ROM.Params)

noncomputable def power (secret peer : Word) :=
  out1 (impl P p t) KeyExchange.Alg.alice2 (KeyExchange.paramsWord p) [secret,peer]

noncomputable def derive (u v ids idr secret peer : Word)
    (ephemeral : Option (Word × Word × Word)) (s : State) : PMF (Word × State) := do
  let w ← power P p t secret peer
  let extra ← match ephemeral with
    | none => PMF.pure none
    | some (pub,sk,pk) => (power P p t sk pk).map fun z => some (pub,z)
  (ROMHashImpl.kdf h).out1 h 0 (ROMKDF.paramsWord h) [coordinate extra u v w ids idr] s

noncomputable def componentCost :=
  2*((impl P p t).machine KeyExchange.Alg.alice2).cost + ROMKDF.cost (ROMHashImpl.kdf h)

theorem costBound : componentCost P p t h ≤
    2*costC*(P.width+t+p.secBits+p.corrBits+1)^4 + ROMHashImpl.kdfCap h + 2*h.outLen + 1298 := by
  have bound := cost_le (P := P) p t
  unfold KeyExchange.cost at bound
  unfold componentCost Machine.cost
  rw [ROMHashImpl.kdf_cost]
  rw [mul_assoc]
  omega

end Foundations.DHSigncryptionDerive
