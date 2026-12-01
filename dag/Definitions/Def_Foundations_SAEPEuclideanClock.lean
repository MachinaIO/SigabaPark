import Definitions.Def_Foundations_SAEPShortSolver

/-! # Fixed-clock stack evaluation of the short RSA congruence decoder
Descent pushes one public arithmetic frame per round. Ascent performs
the divisions in reverse order, one per round, with empty-stack stuttering. -/
namespace Foundations.SAEPEuclideanClock
open SAEPEuclideanStep SAEPShortSolver

structure Frame where
  n : ℤ
  a : ℤ
  k : ℤ
  s : ℤ
  c : ℤ

def back (f : Frame) (v : Option ℤ) := v.map (fun j => index f.n f.a f.k (lift f.n f.s f.c j))

inductive Phase where
  | descend (n a b k : ℤ)
  | ret (v : Option ℤ)

abbrev Config := Phase × List Frame

def step (w : ℤ) : Config → Config
  | (.ret v,st) => (.ret v,st)
  | (.descend n a b k,st) =>
    let s := slope n a
    let c := offset n a b k
    if k<0 then (.ret none,st) else
    if c<w then (.ret (some (index n a k 0)),st) else
    if s=0 then (.ret none,st) else
      (.descend s (-n) (c-n) (wraps n s c k-1),⟨n,a,k,s,c⟩::st)

def value : Phase → Option ℤ
  | .descend .. => none
  | .ret v => v

def pop : Option ℤ × List Frame → Option ℤ × List Frame
  | (v,[]) => (v,[])
  | (v,f::st) => (back f v,st)

theorem invariant (w : ℤ) (fuel : ℕ) (q : Phase) (st : List Frame) :
    let z := (step w)^[fuel] (q,st)
    z.2.length≤fuel+st.length ∧ z.2.foldl (fun v f => back f v) (value z.1) =
      st.foldl (fun v f => back f v) (match q with
      | .ret v => v
      | .descend n a b k => solve fuel n a b k w) := by
  induction fuel generalizing q st with
  | zero => cases q <;> simp [solve,value]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases q with
    | ret v =>
      obtain ⟨hl,he⟩ := ih (.ret v) st
      exact ⟨by change ((step w)^[fuel] (Phase.ret v,st)).2.length≤_;omega,he⟩
    | descend n a b k =>
      simp only [step,solve]
      split
      · obtain ⟨hl,he⟩ := ih (.ret none) st;exact ⟨by omega,he⟩
      split
      · obtain ⟨hl,he⟩ := ih (.ret (some (index n a k 0))) st;exact ⟨by omega,he⟩
      split
      · obtain ⟨hl,he⟩ := ih (.ret none) st;exact ⟨by omega,he⟩
      · obtain ⟨hl,he⟩ := ih (.descend (slope n a) (-n) (offset n a b k-n)
            (wraps n (slope n a) (offset n a b k) k-1))
            (⟨n,a,k,slope n a,offset n a b k⟩::st)
        exact ⟨by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hl,he⟩

theorem unwind (fuel : ℕ) (v : Option ℤ) (st : List Frame) (h : st.length≤fuel) :
    pop^[fuel] (v,st)=(st.foldl (fun x f => back f x) v,[]) := by
  induction fuel generalizing v st with
  | zero => cases st <;> simp_all
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases st with
    | nil => exact ih v [] (by simp)
    | cons f st => exact ih (back f v) st (by simpa using h)

def decoder (n a b B : ℕ) :=
  let z := (step B)^[n.size] (.descend n a b ((B:ℤ)-1),[])
  (pop^[n.size] (value z.1,z.2)).1

theorem law (n a b B : ℕ) : decoder n a b B=SAEPShortSolver.recover n a b B := by
  obtain ⟨hl,he⟩ := invariant B n.size (.descend n a b ((B:ℤ)-1)) []
  dsimp only [decoder]
  rw [unwind _ _ _ (by simpa using hl)]
  exact he
end Foundations.SAEPEuclideanClock
