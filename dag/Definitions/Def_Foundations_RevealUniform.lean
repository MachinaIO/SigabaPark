import Definitions.Def_Foundations_RevealRandomTable
import Definitions.Def_Foundations_SaltedNativeCost

/-! # Uniform cost and advantage of the raw repeated-inversion reduction
The private advice is one coordinate and a sampled table. The description
length counts the compiled reveal words and the two public-key fragments. -/
namespace Foundations.RevealUniform
open SigabaNeo TDFExchange MerkleBounds RevealTapeDriver RevealCoordinate RevealPlantedGame RevealRandomTable
open ThresholdFormulaLookup (Table)
open scoped ENNReal

def bound (T R N n : ℕ) := 500000*(500000*SessionSplice.cap N (2*(n*(2*N+1)))*
  (overhead T (R+1) (localCost T (R+1) n (n+R+1))))*(routeK*(T+1)^4)

theorem cost {X : Type} {n : ℕ} (A : Machine 1) (N R : ℕ) (f : W → W) (word : X → W)
    (t : Vec n X) (j : Fin n) (hw : ∀ x,(word x).length≤R) (hf : ∀ x,(f (word x)).length≤N) :
    (machine A N R f word t j).cost≤bound A.time R N n*A.cost := by
  have L : (full t word).length=n := by simp [full,rows]
  have row : ∀ z∈full t word,z.1.length+z.2.length≤n+R+1 := by
    intro z hz;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hz
    have h:=hw (t i);have := i.isLt
    simp [unary];omega
  have len : (block (unary j.val) (full t word)).length≤n := by
    exact (List.length_filter_le ..).trans_eq L
  have all : ∀ z∈images f word t,z.length≤N := by
    intro z hz;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hz;exact hf _
  have left := Glue.length_encodeTuple_le ((images f word t).take j.val) N (fun x h => all x (List.mem_of_mem_take h))
  have right := Glue.length_encodeTuple_le ((images f word t).drop (j.val+1)) N (fun x h => all x (List.mem_of_mem_drop h))
  have leftN : ((images f word t).take j.val).length≤n := by simp [images]
  have rightN : ((images f word t).drop (j.val+1)).length≤n := by simp [images]
  have lw := left.trans (Nat.mul_le_mul_right _ leftN)
  have rw' := right.trans (Nat.mul_le_mul_right _ rightN)
  have sides : (pre f word t j).length+(post f word t j).length≤2*(n*(2*N+1)) := by unfold pre post;omega
  apply (RevealPlantedGame.cost A N (R+1) (n+R+1) (full t word) row (unary j.val) (pre f word t j) (post f word t j)).trans
  unfold bound
  rw [show ∀ a b c z : ℕ,500000*(500000*a*(b*z))*c=500000*(500000*a*b)*c*z by intros;ring]
  unfold SessionSplice.cap overhead localCost;dsimp only;gcongr

structure Input where
  T : ℕ
  R : ℕ
  N : ℕ
  n : ℕ
def size (i : Input) := i.T+i.R+i.N+i.n
theorem polynomial : Poly size (fun i => bound i.T i.R i.N i.n) := by
  have t : Poly size Input.T := linear fun i => by unfold size;omega
  have r : Poly size Input.R := linear fun i => by unfold size;omega
  have v : Poly size Input.N := linear fun i => by unfold size;omega
  have n : Poly size Input.n := linear fun i => by unfold size;omega
  dsimp only [bound,SessionSplice.cap,overhead,localCost]
  repeat' first | with_reducible assumption | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem security : ∃ C d : ℕ,∀ (X : Type) [Fintype X] [Nonempty X] (n : ℕ) [NeZero n]
    (A : Machine 1) (N R : ℕ) (word : X → W) (f : W → W) (hw : ∀ x,(word x).length≤R)
    (hf : ∀ x,(f (word x)).length≤N),∃ B : Machine,
    B.cost≤C*(A.time+R+N+n+1)^d*A.cost ∧ realGame A f word n true≤n*single B f word true := by
  obtain ⟨C,d,poly⟩:=polynomial
  refine ⟨C,d,?_⟩;intro X inst nonempty n nz A N R word f hw hf
  obtain ⟨j,t,adv⟩:=reduction (n:=n) A N R word f hw hf
  exact ⟨_,(cost A N R f word t j hw hf).trans (Nat.mul_le_mul_right _ (poly ⟨A.time,R,N,n⟩)),adv⟩
end Foundations.RevealUniform
