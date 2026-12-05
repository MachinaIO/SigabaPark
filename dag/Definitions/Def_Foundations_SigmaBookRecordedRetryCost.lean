import Definitions.Def_Foundations_SigmaBookRecordTapes

namespace Foundations.SigmaBookRecordedRetryCost
open SigabaNeo Cslib SigmaBookReplay SigmaBookBitmap SigmaBookRecordTapes
theorem uniform : ∃ K d : ℕ, ∀ (A : Machine 1) (x : List Bool) (i : Lengths) (B h : ℕ),
    (recorder A x i B h).cost≤K*(A.cost+x.length+SigmaBookReplay.size i+B+h+1)^d := by
  obtain ⟨U,e,hu⟩ := SigmaBookReplay.uniform
  obtain ⟨V,f,hv⟩ := SigmaBookBitmapCost.uniform
  refine ⟨500000*U*V,e+f,?_⟩
  intro A x i B h
  let n := A.cost+x.length+SigmaBookReplay.size i+B+h+1
  have h1 : SigmaBookReplay.size i+1≤n := by unfold n;omega
  let arg : SigmaBookBitmapCost.Arg := ⟨A,x,i.coinsBefore+i.coinsAfter,B,h⟩
  have h2 : SigmaBookBitmapCost.size arg+1≤n := by simp [arg,n,SigmaBookBitmapCost.size,SigmaBookReplay.size,before,after];omega
  calc
    _ ≤ 500000 * (sampler i).M.cost * (bitmap A x (i.coinsBefore+i.coinsAfter) B h).cost := Machine.cost_andThenLin_le_mul (sampler i).M (bitmap A x (i.coinsBefore+i.coinsAfter) B h) 
    _ ≤ 500000*(U*n^e)*(V*n^f) := Nat.mul_le_mul (Nat.mul_le_mul_left _ ((hu i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)))) ((hv arg).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)))
    _ = _ := by change _ = 500000*U*V*n^(e+f);rw [pow_add];ring
end Foundations.SigmaBookRecordedRetryCost
