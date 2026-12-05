import Definitions.Def_Foundations_ThresholdBLSEmbedding

/-! Row elimination for the span-program masking direction. Each pivot is selected
by scanning the free coordinates; no coalition-indexed choice of witnesses is used. -/
namespace Foundations.ThresholdBLSKernel
open Pairing ThresholdBLSLinear
variable (P : Certified.Params) {d : ℕ}
abbrev V := F P × (Fin d → F P)
abbrev Endo := V P (d:=d) →ₗ[F P] V P (d:=d)
abbrev Form := ThresholdSpanSharing.Form (F P) (Fin d → F P)

def unit (j : Fin d) : V P (d:=d) := (0,fun i => if j=i then 1 else 0)

theorem tail_sum (r : Fin d → F P) : (∑ j,r j • unit P j)=(0,r) := by
  apply Prod.ext
  · change LinearMap.fst (F P) (F P) (Fin d → F P) _=0
    simp [map_sum,unit]
  · change LinearMap.snd (F P) (F P) (Fin d → F P) _=r
    rw [map_sum]
    funext i
    simp [unit,Finset.sum_apply,Pi.smul_apply,mul_ite]

def pivot (T : Endo P (d:=d)) (f : Form P) :=
  (List.finRange d).find? (fun j => decide (f (T (unit P j))≠0))

noncomputable def subtract (g : Form P (d:=d)) (j : Fin d) :
    Endo P (d:=d) := LinearMap.id - ((g (unit P j))⁻¹ • g).smulRight (unit P j)

noncomputable def step (T : Endo P (d:=d)) (f : Form P) := match pivot P T f with
  | none => T
  | some j => T.comp (subtract P (f.comp T) j)

theorem subtract_apply (g : Form P (d:=d)) (j : Fin d) (x : V P) :
    subtract P g j x=x-((g (unit P j))⁻¹*g x) • unit P j := by rfl

theorem step_fst (T : Endo P (d:=d)) (f : Form P) (fst : ∀ x,(T x).1=x.1) (x : V P) :
    (step P T f x).1=x.1 := by
  unfold step
  split
  · exact fst _
  · simp [LinearMap.comp_apply,fst,subtract_apply,unit]

theorem fixed (T : Endo P (d:=d)) (f : Form P) (w : V P) (fix : T w=w) (zero : f w=0) :
    step P T f w=w := by
  unfold step
  split
  · exact fix
  · simp [LinearMap.comp_apply,subtract_apply,fix,zero]

theorem preserves (T : Endo P (d:=d)) (f g : Form P) (h : ∀ x,g (T x)=0) (x : V P) :
    g (step P T f x)=0 := by unfold step;split <;> apply h

theorem kills (T : Endo P (d:=d)) (f : Form P) (w : Fin d → F P) (fix : T (1,w)=(1,w))
    (zero : f (1,w)=0) (x : V P) : f (step P T f x)=0 := by
  let g := f.comp T
  have hw : g (1,w)=0 := by simp [g,fix,zero]
  unfold step
  split
  next hp =>
    have tail (r : Fin d → F P) : g (0,r)=0 := by
      rw [←tail_sum P r,map_sum]
      apply Finset.sum_eq_zero
      intro j _
      have hn := List.find?_eq_none.mp hp j (by simp)
      have hz : g (unit P j)=0 := by simpa [g] using hn
      simp [map_smul,hz]
    have decomp : ((1,w) : V P)=(1,(0 : Fin d → F P))+(0,w) := by simp
    rw [decomp,map_add,tail,add_zero] at hw
    have dx : x=x.1 • (1,(0 : Fin d → F P))+(0,x.2) := by ext <;> simp
    change g x=0
    rw [dx,map_add,map_smul,hw,tail,smul_zero,add_zero]
  next j hp =>
    have hn := List.find?_some hp
    have ne : g (unit P j)≠0 := by simpa [g] using hn
    change g (subtract P g j x)=0
    rw [subtract_apply,map_sub,map_smul]
    change g x - (g (unit P j))⁻¹*g x*g (unit P j)=0
    field_simp <;> simp

noncomputable def reduce (fs : List (Form P (d:=d))) : Endo P (d:=d) := fs.foldl (step P) LinearMap.id

theorem scan_fst (fs : List (Form P (d:=d))) (T : Endo P)
    (h : ∀ x,(T x).1=x.1) : ∀ x,(fs.foldl (step P) T x).1=x.1 := by
  induction fs generalizing T with
  | nil => exact h
  | cons f fs ih => exact ih _ (step_fst P T f h)

theorem scan_preserves (fs : List (Form P (d:=d))) (T : Endo P) (g : Form P)
    (h : ∀ x,g (T x)=0) : ∀ x,g (fs.foldl (step P) T x)=0 := by
  induction fs generalizing T with
  | nil => exact h
  | cons f fs ih => exact ih _ (preserves P T f g h)

theorem scan_kills (fs : List (Form P (d:=d))) (w : Fin d → F P) (feasible : ∀ f∈fs,f (1,w)=0)
    (T : Endo P) (fix : T (1,w)=(1,w)) : ∀ f∈fs,∀ x,f (fs.foldl (step P) T x)=0 := by
  induction fs generalizing T with
  | nil => simp
  | cons f fs ih =>
    intro g hg
    have hf := feasible f (.head _)
    rcases List.mem_cons.mp hg with rfl|hg
    · exact scan_preserves P fs _ _ (kills P T g w fix hf)
    · exact ih (fun _ h => feasible _ (.tail _ h)) _ (fixed P T f _ fix hf) g hg

noncomputable def direction (fs : List (Form P (d:=d))) := (reduce P fs (1,0)).2

theorem hidden {N : ℕ} (mat : Fin N → Form P (d:=d)) (J : Finset (Fin N))
    (denied : ¬ThresholdSpanSharing.accepts mat J) (i : Fin N) (hi : i∈J) :
    let fs := ((List.finRange N).filter (fun j => decide (j∈J))).map mat
    ThresholdBLSEmbedding.slope P mat (direction P fs) i=0 := by
  let fs := ((List.finRange N).filter (fun j => decide (j∈J))).map mat
  obtain ⟨w,hw⟩ := ThresholdBLSEmbedding.hidden P mat J denied
  have feasible : ∀ f∈fs,f (1,w)=0 := by
    intro f hf
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
    exact hw ⟨j,by simpa using (List.mem_filter.mp hj).2⟩
  have last := scan_kills P fs w feasible LinearMap.id rfl (mat i)
    (List.mem_map.mpr ⟨i,by simp [hi],rfl⟩) (1,0)
  have fst := scan_fst P fs LinearMap.id (fun _ => rfl) (1,0)
  have coordinates : (1,direction P fs)=reduce P fs (1,0) := Prod.ext fst.symm rfl
  change mat i (1,direction P fs)=0
  rw [coordinates]
  exact last

end Foundations.ThresholdBLSKernel
