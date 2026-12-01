import Definitions.Def_Foundations_HORSTFrontierFinder
/-! # Locating a compression collision from a forged individual HORST path
Compare the digest on each ancestor of the forged opening with the authentic
one. When the child digests first differ below an equal parent digest, output
the actual ordered inputs to that parent. -/
namespace Foundations.HORSTPathFinder
open HORST HORSTFrontierFinder
variable {Y : Type} [DecidableEq Y]

def find (h : Y × Y → Y) : (d : ℕ) → (Index d → Y) → Index d → Y → List Y → Option (Pair Y)
  | 0,_,_,_,_ => none
  | _+1,_,_,_,[] => none
  | d+1,ys,i,y,s::ss => do
    let child ← climb h d (Fin.tail i) y ss
    let sub := fun j => ys (Fin.cons (i 0) j)
    if child = tree h d sub then find h d sub (Fin.tail i) y ss
    else some ((if i 0 then (s,child) else (child,s)),
      (tree h d (fun j => ys (Fin.cons false j)),tree h d (fun j => ys (Fin.cons true j))))

theorem extracts (h : Y × Y → Y) : ∀ d (ys : Index d → Y) i y ss,
    climb h d i y ss=some (tree h d ys) → y≠ys i → wins h (find h d ys i y ss)
  | 0,ys,i,y,[],ok,ne => by
    have eq : i=Fin.elim0:=funext (fun j =>j.elim0)
    exact False.elim (ne (eq ▸ Option.some.inj ok))
  | 0,_,_,_,_::_,ok,_ => by cases ok
  | _+1,_,_,_,[],ok,_ => by cases ok
  | d+1,ys,i,y,s::ss,ok,ne => by
    let sub:=fun j =>ys (Fin.cons (i 0) j)
    cases hd : climb h d (Fin.tail i) y ss with
    | none => simp [climb,hd] at ok
    | some c =>
      rw [find,hd];change wins h (if c=tree h d sub then find h d sub (Fin.tail i) y ss else some _)
      by_cases eq : c=tree h d sub
      · rw [if_pos eq]
        exact extracts h d sub (Fin.tail i) y ss (hd.trans (congrArg some eq)) (by simpa [sub] using ne)
      · rw [if_neg eq]
        cases b : i 0 <;> simp_all [wins,climb,tree,sub]
end Foundations.HORSTPathFinder
