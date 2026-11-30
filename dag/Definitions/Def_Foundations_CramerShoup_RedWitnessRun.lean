import Definitions.Def_Foundations_CramerShoup_RedQueryBound
import Definitions.Def_Foundations_CramerShoup_RedWitness
import Definitions.Def_Foundations_Impl_SchnorrID_Split

/-! # Coupling a stored witness to the TCR game's collision flag

The proof records a witness alongside the unmodified game. Forgetting the witness
recovers the original adaptive run. Forgetting the flag recovers the state used
by the wrapper. A raised flag implies a winning saved witness on every run.
-/
namespace Foundations.CSM.WitnessRun
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CramerShoup
abbrev Word := List Bool
abbrev History := List Word
abbrev Trace := (History × Bool) × Word
variable (C : Comp) (r : Rest) (β γ : ℕ)

def target := encodeTuple [C.P.elt β,C.P.elt γ]

noncomputable def update (q : Fin 2 × Word) (old : Word) :=
  if q.1 = PKE.encOp then old else recordWitness C r.s (target C β γ) q.2 old

theorem raised (b : Bool) (k : Word) (dq : Word → PMF Word) (q : Fin 2 × Word) (s : History × Bool)
    (y : Word × History × Bool) (hy : y ∈ (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) k dq
      (badColl C 0 r β γ) q s).support) :
    y.2.2 = true → s.2 = true ∨ q.1 ≠ PKE.encOp ∧ Coll C r β γ q.2 := by
  classical
  unfold hybO at hy
  by_cases h : q.1 = PKE.encOp
  · simp only [h,ite_true] at hy
    split at hy
    · simp at hy; subst y; exact Or.inl
    · split at hy
      · rw [PMF.mem_support_map_iff] at hy; obtain ⟨_,_,rfl⟩ := hy; exact Or.inl
      · simp at hy; subst y; exact Or.inl
  · simp only [h,ite_false] at hy
    split at hy
    · simp at hy; subst y; exact Or.inl
    · rw [PMF.mem_support_map_iff] at hy; obtain ⟨_,_,rfl⟩ := hy
      simp only [Bool.or_eq_true,raises,badColl]
      rintro (prev|hc)
      · exact Or.inl prev
      · exact Or.inr ⟨h,(of_decide_eq_true hc).2⟩

variable (b : Bool) (k : Word) (dq : Word → PMF Word)

noncomputable def tracked : Fin 2 × Word → StateT Trace PMF Word := fun q (s,w) =>
  (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) k dq (badColl C 0 r β γ) q s).map
    fun y => (y.1,(y.2,update C r β γ q w))

noncomputable def recorder : Fin 2 × Word → StateT (History × Word) PMF Word := fun q (h,w) =>
  ((hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) k dq (fun _ => False) q (h,false)).map proj).map
    fun y => (y.1,(y.2,update C r β γ q w))

def forget (s : Trace) : History × Word := (s.1.1,s.2)

theorem tracked_game (A : Machine 2) (x : Word) :
    A.runWith (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) k dq (badColl C 0 r β γ)) x ([],false) =
      (A.runWith (tracked C r β γ b k dq) x (([],false),[])).map fun y => (y.1,y.2.1) := by
  refine Relay.runWith_stateMap (tracked C r β γ b k dq) _ Prod.fst ?_ _ (([],false),[])
  intro q s; simp [tracked,PMF.map_comp,Function.comp_def]; exact (PMF.map_id _).symm

theorem tracked_recorder (A : Machine 2) (x : Word) :
    A.runWith (recorder C r β γ b k dq) x ([],[]) =
      (A.runWith (tracked C r β γ b k dq) x (([],false),[])).map fun y => (y.1,forget y.2) := by
  refine Relay.runWith_stateMap (tracked C r β γ b k dq) _ forget ?_ _ (([],false),[])
  rintro q ⟨⟨hist,flag⟩,w⟩
  simp only [recorder,tracked,forget]
  rw [← hybO_proj C b (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) k dq (badColl C 0 r β γ)
    (fun _ => False) q hist flag]
  simp [PMF.map_comp,Function.comp_def,proj]

def Inv (s : Trace) :=
  (s.1.2 = true → s.2 ≠ []) ∧ (s.2 ≠ [] → WinningWitness C r.s (target C β γ) s.2)

theorem collision_nonempty (x old : Word) (hc : Coll C r β γ x)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b])) :
    recordWitness C r.s (target C β γ) x old ≠ [] := by
  by_cases he : old = []
  · obtain ⟨_,hn,hd⟩ := candidate_collides C r β γ x hdom hc
    have hh := padPair_preserves_collision C r β γ x hc
    have hlen := padPair_length C x
    rw [recordWitness,if_pos he]
    unfold target
    rw [hh,if_pos ⟨hd,Ne.symm hn⟩]
    intro eq
    rw [hh,eq] at hlen
    simp [pairLen] at hlen
  · simpa [recordWitness,he] using he

theorem tracked_inv (hβ : β < C.P.q) (hγ : γ < C.P.q)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b]))
    (A : Machine 2) (x : Word) (y : Word × Trace)
    (hy : y ∈ (A.runWith (tracked C r β γ b k dq) x (([],false),[])).support) : Inv C r β γ y.2 := by
  apply Split.support_runWith_inv (tracked C r β γ b k dq) (Inv C r β γ) _ (A.machine.runOracle A.time x)
    (([],false),[]) (by simp [Inv]) y hy
  intro q s hs z hz
  rw [tracked,PMF.mem_support_map_iff] at hz
  obtain ⟨a,ha,rfl⟩ := hz
  have hflag := raised C r β γ b k dq q s.1 a ha
  rcases hs with ⟨hold,hvalid⟩
  have ht : (target C β γ).length = pairLen C := by simp [target,encodeTuple_cons,encodeTuple_nil,length_elt,pairLen]; omega
  by_cases h : q.1 = PKE.encOp
  · refine ⟨fun h' => ?_,?_⟩
    · have := (hflag h').resolve_right (by simp [h])
      simpa [update,h] using hold this
    · simpa [update,h] using hvalid
  · constructor
    · intro h'
      rcases hflag h' with prev|⟨_,coll⟩
      · have he := hold prev
        simpa [update,h,recordWitness,he] using he
      · simpa [update,h] using collision_nonempty C r β γ q.2 s.2 coll hdom
    · simpa [update,h] using recordWitness_valid C r.s (target C β γ) q.2 s.2 ht (hdom β γ hβ hγ) hvalid

theorem flag_le_witness (hβ : β < C.P.q) (hγ : γ < C.P.q)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b]))
    (A : Machine 2) (x : Word) :
    (A.runWith (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) k dq (badColl C 0 r β γ)) x ([],false)).toOuterMeasure flag ≤
      (A.runWith (recorder C r β γ b k dq) x ([],[])).toOuterMeasure
        {y | WinningWitness C r.s (target C β γ) y.2.2} := by
  rw [tracked_game C r β γ b k dq A x,tracked_recorder C r β γ b k dq A x,
    PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_mono
  rintro y ⟨hy,hs⟩
  have hi := tracked_inv C r β γ b k dq hβ hγ hdom A x y hs
  exact hi.2 (hi.1 hy)

end Foundations.CSM.WitnessRun
