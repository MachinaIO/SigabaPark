import Definitions.Def_Foundations_PrimeShamir
import CslibFrontier.Probability.Product

/-! Adaptive openings with a separate exposure budget for every challenge label. -/
namespace Foundations.ThresholdGapMultiOpening
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF
variable {I Y : Type} [DecidableEq I]
abbrev Log (I Y : Type) := List (I × Y)
def indices (l : Log I Y) := (l.map Prod.fst).toFinset

def step (allowed : Finset I → Bool) (next : Log I Y → I) (f : I → Y) (l : Log I Y) :=
  let i := next l
  if allowed (insert i (indices l)) then (i,f i)::l else l

def walk (allowed : Finset I → Bool) (next : Log I Y → I) (f : I → Y) : ℕ → Log I Y
  | 0 => []
  | r+1 => step allowed next f (walk allowed next f r)

def agrees (l : Log I Y) (f : I → Y) := ∀ i y,(i,y)∈l → f i=y

theorem path (allowed : Finset I → Bool) (start : allowed ∅=true) (next : Log I Y → I) (f : I → Y) (r : ℕ) :
    let l := walk allowed next f r
    allowed (indices l)=true ∧ agrees l f ∧
      ∀ g, agrees l g → walk allowed next g r=l := by
  induction r with
  | zero => simp [walk,indices,agrees,start]
  | succ r ih =>
    let l := walk allowed next f r
    obtain ⟨size,copy,replay⟩ := ih
    change allowed (indices (step allowed next f l))=true ∧ agrees (step allowed next f l) f ∧
      ∀ g, agrees (step allowed next f l) g → walk allowed next g (r+1)=step allowed next f l
    by_cases hs : allowed (insert (next l) (indices l))=true
    · have he : step allowed next f l=(next l,f (next l))::l := if_pos hs
      rw [he]
      refine ⟨by simpa [indices] using hs,?_,?_⟩
      · intro i y hy
        rcases List.mem_cons.mp hy with h|h
        · cases h;rfl
        · exact copy i y h
      · intro g hg
        change walk allowed next g (r+1)=_
        have sub : agrees l g := fun i y h => hg i y (List.mem_cons_of_mem _ h)
        have hval := hg _ _ List.mem_cons_self
        rw [walk,replay g sub]
        simpa [step,hs,l] using congrArg (fun z => (next l,z)::l) hval
    · have he : step allowed next f l=l := if_neg hs
      rw [he]
      refine ⟨size,copy,?_⟩
      intro g hg
      rw [walk,replay g hg]
      exact if_neg hs

theorem marginals (allowed : Finset I → Bool) (start : allowed ∅=true) (next : Log I Y → I) (r : ℕ) (μ ν : PMF (I → Y))
    (same : ∀ J : Finset (I), allowed J=true →
      μ.map (fun f (i : J) => f i) = ν.map (fun f (i : J) => f i)) :
    μ.map (fun f => walk allowed next f r)=ν.map (fun f => walk allowed next f r) := by
  classical
  ext l
  let V := fun f => walk allowed next f r
  by_cases pos : ∃ f,V f=l
  · obtain ⟨f,rfl⟩ := pos
    let J := indices (V f)
    have hp := path allowed start next f r
    have eq (g : I → Y) : V g=V f ↔ (fun i : J => g i)=(fun i : J => f i) := by
      constructor
      · intro h;funext i
        have hi := i.2
        change i.val ∈ ((V f).map Prod.fst).toFinset at hi
        obtain ⟨⟨j,y⟩,hy,hj⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        change j=i.val at hj
        subst j
        have h' : (i.val,y)∈V g := h ▸ hy
        exact ((path allowed start next g r).2.1 _ y h').trans (hp.2.1 _ y hy).symm
      · intro h
        apply hp.2.2
        intro i y hy
        have hi : i∈J := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,y),hy,rfl⟩)
        exact (congrFun h ⟨i,hi⟩).trans (hp.2.1 i y hy)
    have test (ρ : PMF (I → Y)) : ρ.map V (V f) =
        ρ.map (fun g (i:J) => g i) (fun i:J => f i) := by
      rw [← PMF.toOuterMeasure_apply_singleton,← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
      congr 1
      ext g;exact eq g
    change μ.map V (V f)=ν.map V (V f)
    rw [test,test,same J hp.1]
  · have empty (ρ : PMF (I → Y)) : ρ.map V l=0 :=
      (PMF.apply_eq_zero_iff ..).mpr (fun h => by
        obtain ⟨f,_,hf⟩ := (PMF.mem_support_map_iff ..).mp h
        exact pos ⟨f,hf⟩)
    exact (empty μ).trans (empty ν).symm


variable {N D q : ℕ} [Fact q.Prime]

def fiber (J : Finset (Fin D × Fin N)) (d : Fin D) :=
  Finset.univ.filter fun i : Fin N => (d,i)∈J

def legal (t : ℕ) (J : Finset (Fin D × Fin N)) := decide (∀ d,(fiber J d).card≤t)

noncomputable def game (p : Shamir.Params (ZMod q) (Fin N)) (secrets : Fin D → ZMod q)
    (next : Log (Fin D × Fin N) (ZMod q) → Fin D × Fin N) (r : ℕ) :=
  (pi (fun _ : Fin D => uniformOfFintype (Shamir.Randomness p))).map fun u =>
    walk (legal p.threshold) next (fun z => Shamir.share p (u z.1) (secrets z.1) z.2) r

theorem privacy (p : Shamir.Params (ZMod q) (Fin N)) (a b : Fin D → ZMod q)
    (next : Log (Fin D × Fin N) (ZMod q) → Fin D × Fin N) (r : ℕ) :
    game p a next r = game p b next r := by
  classical
  let U := uniformOfFintype (Shamir.Randomness p)
  let V := fun (s : Fin D → ZMod q) (u : Fin D → Shamir.Randomness p) (z : Fin D × Fin N) =>
    Shamir.share p (u z.1) (s z.1) z.2
  let μ := pi (fun _ : Fin D => U)
  have h := marginals (legal (N:=N) (D:=D) p.threshold) (by simp [legal,fiber]) next r (μ.map (V a)) (μ.map (V b))
  suffices fixed : ∀ J : Finset (Fin D × Fin N),legal p.threshold J=true →
      (μ.map (V a)).map (fun f (j:J) => f j)=(μ.map (V b)).map (fun f (j:J) => f j) by
    simpa only [game,μ,U,V,PMF.map_comp,Function.comp_def] using h fixed
  intro J hj
  let localView := fun (s : Fin D → ZMod q) (d : Fin D) (u : Shamir.Randomness p) (i : fiber J d) =>
    Shamir.share p u (s d) i
  let gather := fun (y : (d : Fin D) → fiber J d → ZMod q) (j : J) =>
    y j.val.1 ⟨j.val.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.property⟩⟩
  have one (d : Fin D) : U.map (localView a d)=U.map (localView b d) := by
    have size := of_decide_eq_true hj d
    exact Shamir.view_indist_of_tailSampler p (Shamir.uniformTailSampler p) _ (by unfold Shamir.authorized;omega) _ _
  have he := congrArg (fun ν => ν.map gather)
    (show pi (fun d => U.map (localView a d))=pi (fun d => U.map (localView b d)) from congrArg pi (funext one))
  rw [pi_map,pi_map] at he
  simpa only [PMF.map_comp,Function.comp_def,gather,localView,μ,V] using he

end Foundations.ThresholdGapMultiOpening
