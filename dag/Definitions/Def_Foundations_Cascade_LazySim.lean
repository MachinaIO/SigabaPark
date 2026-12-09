import Definitions.Def_Foundations_Cascade_LazyWalk
import Definitions.Def_Foundations_Cascade_LevelSample

/-! # Finite-state presentation of the cascade hybrid
The public prefix-free filter records answers already returned. The private
node table stores one finite child cache, a planted marker, or one PRF key per
visited node. Both kinds of table grow only when a query visits new data.
-/
namespace Foundations.Cascade.LazySim
open SigabaNeo Cslib NMAC LazyChildren LazyWalk
abbrev Nodes := NTab Cell

noncomputable def inner (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word)
    (level pos : ℕ) (xs : List Word) (ts : Nodes) : PMF (Word × Nodes) :=
  if xs.length < level+1 then (uniformWord p.keyLen).map (·,ts)
  else walk (fresh p pos) (read p F V (xs.getD level [])) (xs.take level) 0 ts
    (fun y ns => PMF.pure (cascade F y (xs.drop (level+1)),ns))

noncomputable def relate (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word) (ts : Nodes) :=
  complete (realization p F V) ts PMF.pure

theorem eager_walk {D α : Type} (newF : ℕ → PMF D) (ev : D → Word) (u : List Word)
    (j : ℕ) (ts : NTab D) (g : Word → NTab D → PMF α) :
    walk newF (fun f => PMF.pure (ev f,f)) u j ts g =
      match lookN ts u with
      | some f => g (ev f) ts
      | none => (newF (j+ts.length)).bind (fun f => g (ev f) (ts++[(u,f)])) := by
  induction ts generalizing j g with
  | nil => simp [walk,lookN,PMF.pure_bind]
  | cons a ts ih =>
    obtain ⟨k,v⟩ := a
    by_cases h : u=k
    · subst u;simp [walk,lookN]
    · simp only [walk,h,ite_false,ih]
      have hh : lookN ((k,v)::ts) u=lookN ts u := by simp [lookN,List.find?,Ne.symm h]
      rw [hh]
      cases he : lookN ts u <;> simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem step (p : PRF.Params) (F : Word → Word → Word) (V : Word → Word)
    (level pos : ℕ) (xs : List Word) (hw : ∀ w∈xs,w.length=p.inLen) (ts : Nodes) :
    (inner p F V level pos xs ts).bind (fun z => (relate p F V z.2).map (z.1,·)) =
      (relate p F V ts).bind (nodeI p.keyLen level (level+1)
        (selAt (selM p F pos) pos (PMF.pure V)) (ansM F level) xs) := by
  by_cases hs : xs.length < level+1
  · simp only [inner,hs,ite_true,PMF.bind_map]
    change ((uniformWord p.keyLen).bind fun y => (relate p F V ts).map (y,·)) = _
    have e : nodeI p.keyLen level (level+1) (selAt (selM p F pos) pos (PMF.pure V)) (ansM F level) xs = fun fs => (uniformWord p.keyLen).map (·,fs) := by funext fs;simp [nodeI,hs]
    rw [e]
    exact PMF.bind_comm _ _ (fun y fs => PMF.pure (y,fs)) 
  · have hi : level < xs.length := by omega
    have hx : (xs.getD level []).length=p.inLen := by rw [List.getD_eq_getElem _ _ hi];exact hw _ (List.getElem_mem hi)
    let r := realization p F V
    let u := xs.take level
    let newF := selAt (selM p F pos) pos (PMF.pure V)
    let key := xs.getD level []
    let g := fun (y : Word) (fs : NTab (Word → Word)) => PMF.pure (cascade F y (xs.drop (level+1)),fs)
    have H := commute (fresh p pos) newF (read p F V key) (fun f => f key) r (fresh_law p F V pos)
      (read_law p F V key hx) u 0 ts g
    simp only [inner,hs,ite_false,walk_bind,PMF.pure_bind]
    unfold relate
    simp only [PMF.map,complete_bind,PMF.pure_bind]
    refine H.trans ?_
    apply congrArg (complete r ts)
    funext fs
    rw [eager_walk]
    unfold nodeI
    rw [if_neg hs]
    cases he : lookN fs u <;>
      simp [g,u,key,newF,ansM,PMF.map] at he ⊢
    all_goals rfl

theorem output_eq (p : PRF.Params) (ell s : ℕ) (F : Word → Word → Word) (V : Word → Word)
    (level pos : ℕ) (A : Machine 1) :
    (A.runWith (pfW (cp p ell s) (inner p F V level pos)) (PrefixFreePRF.paramsWord (cp p ell s)) ([],[])).map Prod.fst =
      nodeOut (cp p ell s) level (level+1) (selAt (selM p F pos) pos (PMF.pure V)) (ansM F level) A := by
  have h := pfW_sim (cp p ell s) (inner p F V level pos)
    (nodeI p.keyLen level (level+1) (selAt (selM p F pos) pos (PMF.pure V)) (ansM F level))
    (relate p F V) (fun _ => True) (by intros;trivial)
    (fun _ ts xs _ h _ => step p F V level pos xs h.2.1.2 ts) A (PrefixFreePRF.paramsWord (cp p ell s)) [] [] trivial
  simpa only [relate,complete,PMF.pure_bind,nodeOut,cp,cascadeParams] using h

/-- At the capped last level every accepted query is short. -/
theorem output_cap (p : PRF.Params) (ell s : ℕ) (F : Word → Word → Word) (V : Word → Word)
    (pos : ℕ) (A : Machine 1) :
    (A.runWith (pfW (cp p ell s) (inner p F V ell pos)) (PrefixFreePRF.paramsWord (cp p ell s)) ([],[])).map Prod.fst =
      idealOut p ell s A := by
  have h := pfW_rep (cp p ell s) (inner p F V ell pos)
    (fun _ (u : Unit) => (uniformWord p.keyLen).map (·,u)) (fun _ _ => ()) (fun _ => True)
    (by intros; trivial) (by
      intro st ts xs _ hacc _
      have hl : xs.length ≤ ell := hacc.2.1.1
      rw [inner,if_pos (by omega),PMF.map_comp]
      rfl) A (PrefixFreePRF.paramsWord (cp p ell s)) [] [] trivial
  unfold idealOut PrefixFreePRF.pfExp PrefixFreePRF.idealFun
  rw [PMF.pure_bind]
  exact h.trans (pfW_unit (cp p ell s) (fun (_ : Unit) _ => uniformWord p.keyLen) A _ [] ())

/-- The two compiled samplers select the finite-table experiment prescribed by the reduction. -/
theorem sampled_output (p : PRF.Params) (ell s t1 t2 : ℕ) (F : Word → Word → Word) (V : Word → Word)
    (A : Machine 1) :
    ((LevelSample.machine ell t1).run []).bind (fun w =>
      ((LevelSample.machine (2^t2) t2).run []).bind fun i =>
        (A.runWith (pfW (cp p ell s) (inner p F V w.length i.length))
          (PrefixFreePRF.paramsWord (cp p ell s)) ([],[])).map Prod.fst) =
      redLaw p ell s F t1 t2 A V := by
  rw [LevelSample.run_machine,PMF.bind_map,redLaw]
  congr 1
  funext w
  rw [Function.comp_apply,LevelSample.run_machine,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro i hi
  obtain ⟨a,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hi
  have hi := Nat.mod_lt (a.val) (Nat.two_pow_pos t2)
  simp only [Function.comp_apply,unary,List.length_replicate]
  rw [Nat.min_eq_right hi.le]
  by_cases hw : w < ell
  · rw [Nat.min_eq_right hw.le,redOut,if_pos hw,output_eq]
  · rw [Nat.min_eq_left (by omega),redOut,if_neg hw,output_cap]

end Foundations.Cascade.LazySim
