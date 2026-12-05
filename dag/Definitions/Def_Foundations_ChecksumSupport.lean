import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card

/-!
# The binary checksum encoding of Boneh–Shoup, §14.2.1, p. 588

A message is represented by the positions of its set bits. The left positions
carry the message and the right positions carry the binary count of its zero
bits, least significant first. This uses exactly `v + (v.log2 + 1)` positions
and agrees with the book's length for power-of-two message lengths.
-/

namespace Foundations.ChecksumSupport

def encode {v : ℕ} (m : Finset (Fin v)) : Finset (Fin v ⊕ Fin (v.log2 + 1)) :=
  m.disjSum (Finset.univ.filter fun i => (v - m.card).testBit i.val)

end Foundations.ChecksumSupport
