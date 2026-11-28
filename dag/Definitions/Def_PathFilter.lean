import Mathlib.SetTheory.Cardinal.Finite

namespace PathFilter

/-- Bits at the vertices, ordered from the left end of a path. -/
def Word : Nat → Type
  | 0 => Unit
  | n + 1 => Bool × Word n

/-- Each vertex equation says its two incident edge-weighted neighbor bits agree.
The first argument after the edges is the incoming term at the left endpoint. -/
def radical : (es : List Bool) → Bool → Word (es.length + 1) → Prop
  | [], incoming, _ => incoming = false
  | b :: es, incoming, v =>
      (b && v.2.1) = incoming ∧ radical es (b && v.1) v.2

/-- Bit vectors annihilated by the symmetric zero-diagonal path matrix. -/
def Kernel (es : List Bool) := {v : Word (es.length + 1) // radical es false v}

/-- One factor of two for each leftmost available nonzero-edge pivot. -/
def weight : List Bool → Nat
  | [] => 1
  | false :: es => weight es
  | [true] => 2
  | true :: _ :: es => 2 * weight es

/-- Sum a statistic over all edge masks of the given length, each counted once. -/
def sumMasks : Nat → (List Bool → Nat) → Nat
  | 0, f => f []
  | n + 1, f => sumMasks n (fun es => f (false :: es)) +
      sumMasks n (fun es => f (true :: es))

end PathFilter
