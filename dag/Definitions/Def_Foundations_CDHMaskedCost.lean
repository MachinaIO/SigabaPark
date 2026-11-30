import Definitions.Def_Foundations_CDHMasked_Games

/-! # Straight-line arithmetic costs for the single-call CDH reductions
Group addition, subtraction and scalar multiplication, and scalar field
arithmetic, are charged one operation each. Variables and literals are free.
The challenge-generation scalar multiplications are counted separately. -/
namespace Foundations.CDHMasked
inductive Scalar where
  | arg (i : Fin 3)
  | mul (x y : Scalar)
  | plus (x y : Scalar)
  | minus (x y : Scalar)
  | inv (x : Scalar)
inductive GroupCode where
  | arg (i : Fin 5)
  | plus (x y : GroupCode)
  | minus (x y : GroupCode)
  | scale (c : Scalar) (x : GroupCode)

def Scalar.ops : Scalar → ℕ
  | .arg _ => 0
  | .mul x y | .plus x y | .minus x y => x.ops+y.ops+1
  | .inv x => x.ops+1
def GroupCode.ops : GroupCode → ℕ
  | .arg _ => 0
  | .plus x y | .minus x y => x.ops+y.ops+1
  | .scale c x => c.ops+x.ops+1

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
def Scalar.eval (s : Fin 3 → ZMod q) : Scalar → ZMod q
  | .arg i => s i
  | .mul x y => x.eval s * y.eval s
  | .plus x y => x.eval s + y.eval s
  | .minus x y => x.eval s - y.eval s
  | .inv x => (x.eval s)⁻¹
def GroupCode.eval (s : Fin 3 → ZMod q) (g : Fin 5 → G) : GroupCode → G
  | .arg i => g i
  | .plus x y => x.eval s g + y.eval s g
  | .minus x y => x.eval s g - y.eval s g
  | .scale c x => c.eval s • x.eval s g

def oneCode : GroupCode := Id.run do
  let γ := Scalar.arg 0
  let μ := Scalar.arg 1
  let ν := Scalar.arg 2
  return .minus (.plus (.plus (.arg 0) (.scale (.mul γ ν) (.arg 1))) (.scale (.mul γ μ) (.arg 2)))
    (.scale (.mul (.mul (.mul γ γ) μ) ν) (.arg 3))

def twoCode : GroupCode := Id.run do
  let g := Scalar.arg 0
  let h := Scalar.arg 1
  let μ := Scalar.arg 2
  return .plus (.minus (.scale (.inv (.minus g h)) (.minus (.arg 2) (.arg 1))) (.scale μ (.arg 3)))
    (.scale (.mul (.plus h g) μ) (.arg 0))

theorem first_costed (e : ZMod q ≃ₗ[ZMod q] G) (A : One q G) (s t : G) :
    oneCode.ops+2 ≤ 15 ∧ first e A s t =
      (uniformS q).bind fun μ => (uniformS q).bind fun ν =>
        (A (μ • e 1) (ν • e 1) s t).map fun z =>
          oneCode.eval ![z.1,μ,ν] ![z.2,s,t,e 1,(0:G)] := by
  constructor
  · decide
  · have he (x : ZMod q) : x • e 1 = e x := by rw [← e.map_smul]; simp [smul_eq_mul]
    simp only [first,he]
    congr 1; funext μ; congr 1; funext ν
    apply congrArg (PMF.map · _)
    funext z
    simp [oneCode,GroupCode.eval,Scalar.eval,extractOne,pow_two]

theorem second_costed (e : ZMod q ≃ₗ[ZMod q] G) (A : Two q G) (s t : G) :
    twoCode.ops+1 ≤ 15 ∧ second e A s t =
      (uniformS q).bind fun μ => (A (μ • e 1) t s).map fun z =>
        twoCode.eval ![z.1,z.2.1,μ] ![t,z.2.2.2.1,z.2.2.2.2,z.2.2.1,(0:G)] := by
  constructor
  · decide
  · have he (x : ZMod q) : x • e 1 = e x := by rw [← e.map_smul]; simp [smul_eq_mul]
    simp only [second,he]
    congr 1
end Foundations.CDHMasked
