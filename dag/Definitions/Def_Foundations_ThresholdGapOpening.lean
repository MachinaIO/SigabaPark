import Definitions.Def_Foundations_PrimeShamir
import CslibFrontier.Probability.PMF.Expect

/-! Ideal share openings for Game 22.11. Along a single associated-data
challenge, a strategy may adaptively select servers after seeing all prior
replies. Repeated servers stay available and count once. Fixed-coalition
privacy implies exact privacy of the entire adaptive transcript. -/
namespace Foundations.ThresholdGapOpening
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability.PMF
variable {N q : ℕ} [Fact q.Prime] {Y : Type}
abbrev Log (N : ℕ) (Y : Type) := List (Fin N × Y)
def indices (l : Log N Y) := (l.map Prod.fst).toFinset

def step (budget : ℕ) (next : Log N Y → Fin N) (f : Fin N → Y) (l : Log N Y) :=
  let i := next l
  if (insert i (indices l)).card≤budget then (i,f i)::l else l

def walk (budget : ℕ) (next : Log N Y → Fin N) (f : Fin N → Y) : ℕ → Log N Y
  | 0 => []
  | r+1 => step budget next f (walk budget next f r)

def agrees (l : Log N Y) (f : Fin N → Y) := ∀ i y,(i,y)∈l → f i=y

theorem path (budget : ℕ) (next : Log N Y → Fin N) (f : Fin N → Y) (r : ℕ) :
    let l := walk budget next f r
    (indices l).card≤budget ∧ agrees l f ∧
      ∀ g, agrees l g → walk budget next g r=l := by
  induction r with
  | zero => simp [walk,indices,agrees]
  | succ r ih =>
    let l := walk budget next f r
    obtain ⟨size,copy,replay⟩ := ih
    change (indices (step budget next f l)).card≤budget ∧ agrees (step budget next f l) f ∧
      ∀ g, agrees (step budget next f l) g → walk budget next g (r+1)=step budget next f l
    by_cases hs : (insert (next l) (indices l)).card≤budget
    · have he : step budget next f l=(next l,f (next l))::l := if_pos hs
      rw [he]
      refine ⟨by simpa [indices] using hs,?_,?_⟩
      · intro i y hy
        rcases List.mem_cons.mp hy with h|h
        · cases h;rfl
        · exact copy i y h
      · intro g hg
        change walk budget next g (r+1)=_
        have sub : agrees l g := fun i y h => hg i y (List.mem_cons_of_mem _ h)
        have hval := hg _ _ List.mem_cons_self
        rw [walk,replay g sub]
        simpa [step,hs,l] using congrArg (fun z => (next l,z)::l) hval
    · have he : step budget next f l=l := if_neg hs
      rw [he]
      refine ⟨size,copy,?_⟩
      intro g hg
      rw [walk,replay g hg]
      exact if_neg hs

theorem marginals (budget : ℕ) (next : Log N Y → Fin N) (r : ℕ) (μ ν : PMF (Fin N → Y))
    (same : ∀ J : Finset (Fin N), J.card≤budget →
      μ.map (fun f (i : J) => f i) = ν.map (fun f (i : J) => f i)) :
    μ.map (fun f => walk budget next f r)=ν.map (fun f => walk budget next f r) := by
  classical
  ext l
  let V := fun f => walk budget next f r
  by_cases pos : ∃ f,V f=l
  · obtain ⟨f,rfl⟩ := pos
    let J := indices (V f)
    have hp := path budget next f r
    have eq (g : Fin N → Y) : V g=V f ↔ (fun i : J => g i)=(fun i : J => f i) := by
      constructor
      · intro h;funext i
        have hi := i.2
        change i.val ∈ ((V f).map Prod.fst).toFinset at hi
        obtain ⟨⟨j,y⟩,hy,hj⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        change j=i.val at hj
        subst j
        have h' : (i.val,y)∈V g := h ▸ hy
        exact ((path budget next g r).2.1 _ y h').trans (hp.2.1 _ y hy).symm
      · intro h
        apply hp.2.2
        intro i y hy
        have hi : i∈J := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(i,y),hy,rfl⟩)
        exact (congrFun h ⟨i,hi⟩).trans (hp.2.1 i y hy)
    have test (ρ : PMF (Fin N → Y)) : ρ.map V (V f) =
        ρ.map (fun g (i:J) => g i) (fun i:J => f i) := by
      rw [← PMF.toOuterMeasure_apply_singleton,← PMF.toOuterMeasure_apply_singleton,
        PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
      congr 1
      ext g;exact eq g
    change μ.map V (V f)=ν.map V (V f)
    rw [test,test,same J hp.1]
  · have empty (ρ : PMF (Fin N → Y)) : ρ.map V l=0 :=
      (PMF.apply_eq_zero_iff ..).mpr (fun h => by
        obtain ⟨f,_,hf⟩ := (PMF.mem_support_map_iff ..).mp h
        exact pos ⟨f,hf⟩)
    exact (empty μ).trans (empty ν).symm

theorem shamir (p : Shamir.Params (ZMod q) (Fin N)) (r : ℕ)
    (next : Log N (ZMod q) → Fin N) (a b : ZMod q) :
    (uniformOfFintype (Shamir.Randomness p)).map (fun u => walk p.threshold next (Shamir.share p u a) r) =
    (uniformOfFintype (Shamir.Randomness p)).map (fun u => walk p.threshold next (Shamir.share p u b) r) := by
  let U := uniformOfFintype (Shamir.Randomness p)
  have h := marginals p.threshold next r (U.map (fun u => Shamir.share p u a)) (U.map (fun u => Shamir.share p u b))
    (fun J hj => by
      simp only [PMF.map_comp,Function.comp_def]
      exact Shamir.view_indist_of_tailSampler p (Shamir.uniformTailSampler p) J
        (by unfold Shamir.authorized;omega) a b)
  simpa only [PMF.map_comp,Function.comp_def,U] using h

end Foundations.ThresholdGapOpening
