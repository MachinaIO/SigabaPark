import Definitions.Def_Foundations_RevealPlantedGame
import Definitions.Def_Foundations_NMAC_Pairs
import CslibFrontier.Probability.Product

/-! # Averaged repeated inversion with an adaptive raw reveal oracle
One uniformly chosen coordinate can be replaced by the inversion challenge.
The other coordinates and the selected position can then be fixed as advice;
the advice contains only the sampled words of the instance. -/
namespace Foundations.RevealRandomTable
open SigabaNeo Turing Cslib Cslib.Probability.PMF SigabaNeo.Tape.Prog
open RevealTapeDriver RevealCoordinate RevealPlantedGame
open ThresholdFormulaLookup (Table lookup)
open scoped ENNReal BigOperators
set_option maxRecDepth 4096
variable {X : Type} [Fintype X] [Nonempty X] {n : ℕ}
abbrev Vec (n : ℕ) (X : Type) := Fin n → X

def full (xs : Vec n X) (word : X → W) := rows (word ∘ xs) (fun _ => false) (List.finRange n)
def images (f : W → W) (word : X → W) (xs : Vec n X) := List.ofFn (fun i => f (word (xs i)))
def pre (f : W → W) (word : X → W) (xs : Vec n X) (j : Fin n) := encodeTuple ((images f word xs).take j.val)
def post (f : W → W) (word : X → W) (xs : Vec n X) (j : Fin n) := encodeTuple ((images f word xs).drop (j.val+1))

theorem splice (f : W → W) (word : X → W) (xs : Vec n X) (j : Fin n) (x : X) :
    encodeTuple (images f word (Function.update xs j x))=
      pre f word xs j++MultiTapeTM.frame (f (word x))++post f word xs j := by
  have set : images f word (Function.update xs j x)=(images f word xs).set j.val (f (word x)) := by
    apply List.ext_getElem (by simp [images]);intro k hk hl
    have lim : k<n := by simpa [images] using hk
    by_cases e : (⟨k,lim⟩ : Fin n)=j
    · subst j;simp [images]
    · have ne : k≠j.val := fun h => e (Fin.ext h)
      simp [images,List.getElem_set,Function.update_apply,e,ne,Ne.symm ne]
  rw [set,List.set_eq_take_append_cons_drop,if_pos (by simpa [images] using j.isLt),GGMHM.encodeTuple_append',encodeTuple_cons]
  simp [pre,post,List.append_assoc]

theorem localEq (xs : Vec n X) (j : Fin n) (x : X) (word : X → W) (q : W) (h : q≠unary j.val) :
    lookup q [] (full (Function.update xs j x) word)=lookup q [] (full xs word) := by
  simp only [full,readRows];split
  · rename_i p
    have ne : Classical.choose p≠j := by
      intro e;apply h;exact (Classical.choose_spec p).2.trans (congrArg (fun k : Fin n => unary k.val) e)
    change true::word (Function.update xs j x (Classical.choose p))=true::word (xs (Classical.choose p))
    rw [Function.update_of_ne ne]
  · rfl

noncomputable def history (A : Machine 1) (f : W → W) (word : X → W) (xs : Vec n X) :=
  A.runWith (logged (fun q => lookup q [] (full xs word))) (encodeTuple (images f word xs)) []
noncomputable def atSlot (A : Machine 1) (f : W → W) (word : X → W) (xs : Vec n X) (j : Fin n) :=
  (history A f word xs).map (score f (unary j.val) (f (word (xs j))))
noncomputable def machine (A : Machine 1) (N R : ℕ) (f : W → W) (word : X → W) (xs : Vec n X) (j : Fin n) :=
  inverter A N (R+1) (full xs word) (unary j.val) (pre f word xs j) (post f word xs j)
noncomputable def single (B : Machine) (f : W → W) (word : X → W) :=
  (uniformOfFintype X).bind fun x => (B.run (f (word x))).map (fun v => decide (f v=f (word x)))

theorem insert (A : Machine 1) (N R : ℕ) (word : X → W) (f : W → W) (vlen : ∀ x,(word x).length≤R)
    (flen : ∀ x,(f (word x)).length≤N) (xs : Vec n X) (j : Fin n) (x : X) :
    atSlot A f word (Function.update xs j x) j true ≤
      (((machine A N R f word xs j).run (f (word x))).map (fun v => decide (f v=f (word x)))) true := by
  let y:=f (word x)
  let idw:=unary j.val
  have legal : Fits (R+1) (full xs word) := fitRows _ _ _ (fun i => vlen _)
  have same : atSlot A f word (Function.update xs j x) j true =
      ((A.runWith (logged (fun q => lookup q [] (full xs word))) (pre f word xs j++MultiTapeTM.frame y++post f word xs j) []).map
        (score f idw y)) true := by
    unfold atSlot history;rw [Function.update_self,splice,PMF.map_apply,PMF.map_apply]
    apply tsum_congr;intro z
    by_cases h : score f idw y z=true
    · simp only [idw,y] at h
      rw [if_pos h.symm,if_pos h.symm]
      have ex : unary j.val ∉ z.2 := (of_decide_eq_true h).1
      exact atom _ _ z.2 (fun q hq => localEq xs j x word q (fun e => ex (e ▸ hq))) _ z.1 []
    · simp only [idw,y] at *;rw [if_neg (Ne.symm h),if_neg (Ne.symm h)]
  exact same.le.trans (advantage A N (R+1) (full xs word) legal f idw (pre f word xs j) (post f word xs j) y (flen x))

open Classical in
noncomputable def wins (xs : Vec n X) (f : W → W) (word : X → W) (z : W × List W) :=
  decide (z.1=encodeTuple [SaltCollisionOutput.field true z.1,SaltCollisionOutput.field false z.1] ∧ ∃ j : Fin n,score f (unary j.val) (f (word (xs j))) z=true)
noncomputable def realGame (A : Machine 1) (f : W → W) (word : X → W) (n : ℕ) :=
  (uniformOfFintype (Vec n X)).bind fun xs => (history A f word xs).map (wins xs f word)

theorem fixedTable (A : Machine 1) (f : W → W) (word : X → W) (xs : Vec n X) :
    ((history A f word xs).map (wins xs f word)) true ≤ ∑ j,atSlot A f word xs j true := by
  classical
  simp only [atSlot,PMF.map_apply,←Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply tsum_le_tsum;intro z
  by_cases h : wins xs f word z=true
  · obtain ⟨_,j,hj⟩:=of_decide_eq_true h
    simp only [h,ite_true]
    apply le_trans _ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
    simp [hj]
  · simp [h]

theorem oneSlot (A : Machine 1) (N R : ℕ) (word : X → W) (f : W → W) (vlen : ∀ x,(word x).length≤R)
    (flen : ∀ x,(f (word x)).length≤N) (j : Fin n) :
    ∃ xs : Vec n X, ((uniformOfFintype (Vec n X)).bind (fun t => atSlot A f word t j)) true ≤
      single (machine A N R f word xs j) f word true := by
  classical
  let win:=fun (t : Vec n X) (x : X) => (((machine A N R f word t j).run (f (word x))).map
    (fun v => decide (f v=f (word x))))
  obtain ⟨best,_,upper⟩ := Finset.exists_max_image Finset.univ
    (fun t : Vec n X => single (machine A N R f word t j) f word true) Finset.univ_nonempty
  refine ⟨best,?_⟩
  rw [bind_uniformOfFintype_update j (fun t => atSlot A f word t j)]
  calc _ ≤ ((uniformOfFintype X).bind (fun x => (uniformOfFintype (Vec n X)).bind (fun t => win t x))) true := by
         simp only [PMF.bind_apply];apply tsum_le_tsum;intro x;apply mul_le_mul_of_nonneg_left _ (zero_le)
         apply tsum_le_tsum;intro t;exact mul_le_mul_of_nonneg_left (insert _ _ _ _ _ vlen flen t j x) (zero_le)
       _ = ((uniformOfFintype (Vec n X)).bind (fun t => single (machine A N R f word t j) f word)) true := by
         rw [PMF.bind_comm];rfl
       _ ≤ _ := NMAC.bind_apply_le_const _ _ _ _ (fun t => upper t (Finset.mem_univ _))

theorem reduction [NeZero n] (A : Machine 1) (N R : ℕ) (word : X → W) (f : W → W)
    (vlen : ∀ x,(word x).length≤R) (flen : ∀ x,(f (word x)).length≤N) :
    ∃ (j : Fin n) (t : Vec n X),realGame A f word n true ≤
      n*single (machine A N R f word t j) f word true := by
  classical
  let rate:=fun j : Fin n => ((uniformOfFintype (Vec n X)).bind (fun t => atSlot A f word t j)) true
  obtain ⟨j,_,best⟩:=Finset.exists_max_image Finset.univ rate Finset.univ_nonempty
  obtain ⟨t,h⟩:=oneSlot A N R word f vlen flen j
  refine ⟨j,t,?_⟩
  calc _ ≤ ∑ j,rate j := by
         simp only [realGame,rate,PMF.bind_apply,←Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
         apply tsum_le_tsum;intro xs;dsimp only;rw [←Finset.mul_sum]
         exact mul_le_mul_of_nonneg_left (fixedTable ..) (zero_le)
       _ ≤ ∑ _i : Fin n,rate j := Finset.sum_le_sum (fun i hi => best i hi)
       _ = n*rate j := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_left h (zero_le)
end Foundations.RevealRandomTable
