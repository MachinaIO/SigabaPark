import Definitions.Def_Foundations_CDHMasked

/-! # The group inputs to the AKE5 and AKE6 random oracle
Boneh–Shoup, pp. 895–896. Additive notation is used for the cyclic group.
Each role computes its input from its local scalars and the public peer
elements. AKE5 binds both identities; AKE6 uses blinded static keys.
-/
namespace Foundations.AKEROMInputs
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G)

structure Core (G : Type) where
  mixed : G
  ephemeral : G
  leftStatic : G
  leftEphemeral : G
  rightStatic : G
  rightEphemeral : G

def left (a x : ZMod q) (b y : G) : Core G :=
  ⟨(a+x) • (b+y),x • y,e a,e x,b,y⟩
def right (a x : G) (b y : ZMod q) : Core G :=
  ⟨(b+y) • (a+x),y • x,a,x,e b,e y⟩

theorem inputs (a x b y : ZMod q) : left e a x (e b) (e y)=right e (e a) (e x) b y := by
  have comm (i j : ZMod q) : i • e j=j • e i := by
    rw [← e.map_smul,← e.map_smul];simp [smul_eq_mul,mul_comm]
  simp only [left,right,← e.map_add,comm (a+x) (b+y),comm x y]

theorem ake5 {K : Type} (H : Core G × List Bool × List Bool → K) (p t : List Bool)
    (a x b y : ZMod q) :
    H (left e a x (e b) (e y),p,t)=H (right e (e a) (e x) b y,p,t) := by
  rw [inputs]

theorem ake6 {K : Type} (H : Core G → K) (a blindP x b blindQ y : ZMod q) :
    H (left e (a+blindP) x (e (b+blindQ)) (e y))=
      H (right e (e (a+blindP)) (e x) (b+blindQ) y) := by
  rw [inputs]

def crossTerm (a : ZMod q) (mixed ephemeral b y : G) := mixed-ephemeral-a • (b+y)

theorem cdh_identity (a x b y : ZMod q) :
    crossTerm a (e ((a+x)*(b+y))) (e (x*y)) (e b) (e y)=e (x*b) := by
  apply e.symm.injective
  simp [crossTerm,smul_eq_mul]
  ring

theorem blinded_identity (a s x b t y : ZMod q) :
    crossTerm (a+s) (e ((a+s+x)*(b+t+y))) (e (x*y)) (e (b+t)) (e y)-t • e x=e (x*b) := by
  rw [cdh_identity]
  apply e.symm.injective
  simp [smul_eq_mul]
  ring

end Foundations.AKEROMInputs
