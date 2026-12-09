import Definitions.Def_Foundations_RSATDF_InvModProg

/-! # Exact quotient and remainder in the short-solution decoder register file
The restoring loop uses coefficient one and a sentinel larger than the
dividend so the quotient register never wraps modulo the sentinel. -/
namespace Foundations.SAEPEuclideanDivision
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo
open RSATDF.MRProg RSATDF.InvModP

def width (W : ℕ) := 2*W+3
def regs (W : ℕ) : Regs := Function.update (Function.update (fun _ => []) iN
  (toBits (width W) (2^(W+1)))) iS1 (toBits (width W) 1)

def kernel : Prog NT := loop (reg iCI) divBody
def input (W x y : ℕ) := G (Function.update (setD (regs W) (x,y*2^W,0)) iCI
  (List.replicate (W+1) false))
def result (W x y : ℕ) := G (Function.update (setD (regs W) (x%y,y/2,x/y)) iCI [])

theorem law (W x y : ℕ) (hx : x<2^W) (hy : y<2^W) (pos : 0<y) :
    run kernel (input W x y)=result W x y := by
  let S := 2^(W+1)
  have posW : 0<2^W := by positivity
  have hS : S<2^(width W) := by apply Nat.pow_lt_pow_right (by decide);unfold width;omega
  have h1 : 1<2^(width W) := by apply Nat.one_lt_pow (by unfold width;omega) (by decide)
  have hS1 : 1<S := by dsimp [S]; rw [pow_succ];omega
  have hh : 2*S≤2^(width W) := by
    rw [Nat.mul_comm,←Nat.pow_succ];apply Nat.pow_le_pow_right (by decide);unfold width;omega
  have xx : x<2^(width W) := by dsimp [S] at hS;rw [pow_succ] at hS;omega
  have yy : y*2^W<2^(width W) := by
    calc _ < 2^W*2^W := Nat.mul_lt_mul_of_pos_right hy posW
         _ = 2^(W+W) := (pow_add ..).symm
         _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold width;omega)
  have zer : 0<2^(width W) := by positivity
  have vn : val ((regs W) iN)=S := by
    simp (config := {decide := true}) [regs,Function.update_apply,toBits_lt hS,S]
  have vs : val ((regs W) iS1)=1 := by simp [regs,toBits_lt h1]
  have ln : ((regs W) iN).length=width W := by simp (config := {decide := true}) [regs,Function.update_apply]
  have hI : DivI (setD (regs W) (x,y*2^W,0)) := by
    constructor <;> simp (config := {decide := true}) [setD,regs,Function.update_apply,
      toBits_lt hS,toBits_lt h1,toBits_lt zer,S] at * <;> first | omega | simp [width]
    intro he
    have bad := congrArg List.length he
    simp at bad
  have hb : BndD (regs W) (x,y*2^W,0) := by
    exact ⟨ln ▸ xx,ln ▸ yy,vn ▸ (by exact Nat.zero_lt_of_lt hS1)⟩
  have loopLaw := run_divLoop (regs W) (x,y*2^W,0) (List.replicate (W+1) false) hI hb (by omega)
  rw [List.length_replicate,vn,vs,dStep_result S 1 x y W pos hx,mul_one,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) (by dsimp [S];rw [pow_succ];omega))] at loopLaw
  exact loopLaw

theorem uniform : ∃ C d : ℕ, ∀ L, timeBound kernel L≤C*(L+1)^d :=
  ⟨tbC kernel,tbD kernel,Prog.timeBound_le kernel (by rfl)⟩
end Foundations.SAEPEuclideanDivision
