import Definitions.Def_Foundations_SubsetSumVerifyCost

/-! Uniform cost of a 20-tape program certified by the modular accumulation
bounds. The estimate includes all states, clock steps and transition bits. -/
namespace Foundations.PrimeShamirTape
open SigabaNeo SigabaNeo.Tape Prog SubsetSumVerifyTape

theorem compiled {p : Prog 20} {c : ℕ} (f : Fits p c) (n : ℕ) (o : Fin 20) :
    (p.toMachine 0 o n).cost ≤ 1000000000000000000*(n+c+10)^3 := by
  have hs : p.size+4≤4100*c+4 := by have := f.1; omega
  have he : Machine.entryBits 20 (p.size+4) 0 ≤ 84+(4100*c+4) := by
    have hz : (p.size+4).size≤p.size+4 := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [Machine.entryBits,Nat.size_zero,Nat.mul_zero,Nat.add_zero]
    omega
  obtain ⟨l,t⟩ := f.2 n
  simp only [cost_toMachine,totalTime,pow_zero,Nat.mul_one]
  calc
    _ ≤ 2*n+2+c*(400*(n+c+1)^2)+(2*(n+c)+2)+6*(4100*c+4)*3^20*(84+(4100*c+4)) := by gcongr
    _ ≤ _ := by nlinarith

end Foundations.PrimeShamirTape
