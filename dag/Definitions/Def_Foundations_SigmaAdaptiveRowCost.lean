import Definitions.Def_Foundations_SigmaAdaptiveRowWriter

namespace Foundations.SigmaAdaptiveRowCost
open SigabaNeo Cslib MerkleBounds ShamirRoot SigmaAdaptiveRowWriter Yao.PrepWriter Cascade.PacketRoute
theorem formBound (N g n k l : ℕ) (hit : Bool) :
    (form N g n k l hit).bound≤1024*(N+g+n+k+l+1) := by
  have pad := Nat.sub_le (g+n) (k+l)
  cases hit <;> simp [form,tuple,framed,cat,slice,field,lit] <;> omega
theorem searchBound (N g n l : ℕ) (ks : List ℕ) (small : ∀ k∈ks,k≤g) :
    (search N g n l ks).bound≤(ks.length+1)*(8192*(N+g+n+l+1)) := by
  induction ks with
  | nil =>
    have h := formBound N g n 0 0 false
    simp only [search,List.length_nil,Nat.zero_add,Nat.one_mul]
    omega
  | cons k ks ih =>
    have le := small k (by simp)
    have tail := ih (fun z hz => small z (by simp [hz]))
    have cost := formBound N g n k l true
    simp only [search,test,List.length_cons,Nat.succ_mul (ks.length+1)]
    omega
theorem uniform : ∃ K d : ℕ,∀ N g n ell,(stage N g n ell).M.cost≤K*(N+g+n+ell+1)^d := by
  refine ⟨GGMHM.KM*50000^2,4,?_⟩
  intro N g n ell
  apply (stage N g n ell).cost.trans
  have bound := searchBound N g n ell (List.range (g+1)) (by intro k hk;simpa using hk)
  simp only [List.length_range] at bound
  change GGMHM.KM*(N+5*(8*(N+1)+2)+2*(search N g n ell (List.range (g+1))).bound+2)^2≤_
  calc
    _ ≤ GGMHM.KM*(50000*(N+g+n+ell+1)^2)^2 := by gcongr <;> nlinarith
    _ = _ := by ring
end Foundations.SigmaAdaptiveRowCost
