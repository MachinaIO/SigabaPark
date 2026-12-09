import Definitions.Def_Foundations_Pairing_Certified

/-!
# Bilinearity certificates on supersingular curves of embedding degree two

The curve y²=x³+x over p≡3 (mod 4) admits the distortion map
(x,y) ↦ (−x,−iy). The degree-two tower and twist below use this map.
The two named instances carry proofs for every pair of source exponents.
A new family member may be admitted with a symbolic proof or through
Certified.admit's complete finite check.
-/
namespace Foundations.Pairing.Supersingular
open DLog

def params (p q x y : ℕ) (cert : List PrattEntry) : Pairing.Params where
  curve := {p:=p, q:=q, a:=1, b:=0, gx:=x, gy:=y, cert:=cert}
  sextic := false
  inverseTwist := false
  xi := (0,0)
  twistA := (1,0)
  twistB := (0,0)
  gx2 := (x,0)
  gy2 := (y,0)

def curve19 := params 19 5 9 4 [(19,2,[2,3,3]),(5,2,[2,2]),(3,2,[2])]
def curve43 := params 43 11 31 25
  [(43,3,[2,3,7]),(11,2,[2,5]),(7,3,[2,3]),(5,2,[2,2]),(3,2,[2])]

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def certified19 : Certified.Params := Certified.ofProof curve19 (by decide +kernel)
  ((Certified.bilinearCheck_iff curve19).mp (by decide +kernel))

def certified43 : Certified.Params := Certified.ofProof curve43 (by decide +kernel)
  ((Certified.bilinearCheck_iff curve43).mp (by decide +kernel))

end Foundations.Pairing.Supersingular
