import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic

namespace SquareZeroSelfKey
open Polynomial
variable {R : Type} [CommRing R]

noncomputable section
def slope (h : R[X]) (a : R) := h.derivative.eval a
def constantPart (h : R[X]) (a : R) := h.eval a-a*slope h a

def native (s m g e A : R) (top : Bool) : R × R :=
  if top then (A+g*m,s*A+e) else (A,s*A+e+g*m)
def target (g : R) (f : R[X]) (top : Bool) : R[X] :=
  if top then -(C g * X * f) else C g*f

def transformed (s a H e : R) (h : R[X]) : R × R :=
  (H-slope h a,s*H+e+constantPart h a)

def binaryDecode (x : ZMod (2^38)) := decide ((x.val + 2^36) % (2^38) ≥ 2^37)

end
end SquareZeroSelfKey
