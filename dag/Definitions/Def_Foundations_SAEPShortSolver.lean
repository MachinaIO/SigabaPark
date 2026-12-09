import Definitions.Def_Foundations_SAEPEuclideanStep
/-! # Short affine witness recovery by Euclidean descent
Reflect the search interval when the canonical slope exceeds half the
modulus. Each recursive call therefore divides the modulus by at least
two, and its return value lifts directly to a high block. -/
namespace Foundations.SAEPShortSolver
open SAEPEuclideanStep
def slope (n a : ℤ) := if 2*(a%n)≤n then a%n else n-a%n
def offset (n a b k : ℤ) := if 2*(a%n)≤n then b%n else (a*k+b)%n
def index (n a k x : ℤ) := if 2*(a%n)≤n then x else k-x

theorem normalized (n a b k x : ℤ) :
    (slope n a * index n a k x + offset n a b k)%n = (a*x+b)%n := by
  unfold slope index offset
  split
  · rw [Int.add_emod_emod]
    have d := Int.emod_add_ediv_mul a n
    have eq : a*x+b=(a%n*x+b)+((a/n)*x)*n := by
      linear_combination x*d.symm
    rw [eq,Int.add_mul_emod_self_right]
  · rw [Int.add_emod_emod]
    have eq : (n-a%n)*(k-x)+(a*k+b) =
        (k-x)*n+((a*x+b)+(k-x)*(a-a%n)) := by ring
    rw [eq,Int.mul_add_emod_self_right]
    have d := Int.emod_add_ediv_mul a n
    rw [show a-a%n=(a/n)*n by omega,←mul_assoc,Int.add_mul_emod_self_right]

theorem reindex (n a b k w x : ℤ) :
    Hit n (slope n a) (offset n a b k) k w (index n a k x) ↔ Hit n a b k w x := by
  unfold Hit; rw [normalized]
  unfold index;split <;> omega

theorem invol (n a k x : ℤ) : index n a k (index n a k x)=x := by
  unfold index;split <;> omega

def solve : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Option ℤ
  | 0,_,_,_,_,_ => none
  | fuel+1,n,a,b,k,w =>
    let s := slope n a
    let c := offset n a b k
    if k<0 then none else
    if c<w then some (index n a k 0) else
    if s=0 then none else
    (solve fuel s (-n) (c-n) (wraps n s c k-1) w).map
      (fun j => index n a k (lift n s c j))

def Spec (P : ℤ → Prop) : Option ℤ → Prop
  | none => ∀ x,¬P x
  | some x => P x

theorem correct (fuel : ℕ) (n a b k w : ℤ) (hn : 0<n) (cap : n<2^fuel) :
    Spec (Hit n a b k w) (solve fuel n a b k w) := by
  induction fuel generalizing n a b k w with
  | zero => simp at cap;omega
  | succ fuel ih =>
    let s := slope n a
    let c := offset n a b k
    have half : 0≤s ∧ 2*s≤n := by
      have pos := Int.emod_nonneg a hn.ne'
      have small := Int.emod_lt_of_pos a hn
      unfold s slope;split <;> omega
    have valid : 0≤c ∧ c<n := by
      unfold c offset;split <;> exact ⟨Int.emod_nonneg _ hn.ne',Int.emod_lt_of_pos _ hn⟩
    have rev (u) (h : Hit n s c k w u) : Hit n a b k w (index n a k u) :=
      (reindex ..).mp (by simpa only [invol] using h)
    change Spec _ (if k<0 then none else if c<w then some _ else if s=0 then none else _)
    split
    · intro x h;obtain ⟨_,_,_⟩ := h;omega
    split
    · apply rev; exact ⟨le_rfl,by omega,by simpa [Int.emod_eq_of_lt valid.1 valid.2] using ‹c<w›⟩
    split
    · intro x h
      obtain ⟨_,_,r⟩ := (reindex ..).mpr h
      change (s * _ + c)%n < w at r
      rw [‹s=0›,zero_mul,zero_add,Int.emod_eq_of_lt valid.1 valid.2] at r
      omega
    · have hs : 0<s := by omega
      have hc : s<2^fuel := by rw [pow_succ] at cap;omega
      have cert := ih s (-n) (c-n) (wraps n s c k-1) w hs hc
      cases eq : solve fuel s (-n) (c-n) (wraps n s c k-1) w with
      | none =>
        rw [eq] at cert
        intro x hx
        obtain ⟨j,hj⟩ := down hn hs valid.1 (by omega : w≤c) ((reindex ..).mpr hx)
        exact cert j hj
      | some j =>
        rw [eq] at cert
        exact rev _ (up hn hs (by omega) valid.2 cert)

def recover (n a b bound : ℕ) : Option ℤ :=
  solve n.size n a b ((bound:ℤ)-1) bound

theorem recover_spec (n a b bound : ℕ) (hn : 0<n) :
    Spec (Hit n a b ((bound:ℤ)-1) bound) (recover n a b bound) :=
  correct n.size n a b ((bound:ℤ)-1) bound (by exact_mod_cast hn) (by exact_mod_cast Nat.lt_size_self n)

end Foundations.SAEPShortSolver
