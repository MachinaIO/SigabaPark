import Definitions.Def_Foundations_ThresholdRuntimeMatrix

/-! Uniform description and clock bounds for the serialized matrix compiler.
A public polynomial-size scalar table is shared in the specification. Every
literal copy of it in the generated tape control is charged in this bound. -/
namespace Foundations.ThresholdRuntimeMatrixCost
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing GlueP GGMHM ElGamalM SigabaNeo.Lattices.Algo
open ThresholdRuntimePath ThresholdFormulaLookup ThresholdRuntimeScan ThresholdRuntimeMatrix
open ThresholdFormulaImageTape (scan scan_shape scan_count)
open ThresholdFormulaSharing (Formula Leaf)
open ThresholdFormulaMatrix ThresholdFormulaPath

def scalarBudget (w A E : ℕ) := w+1+(A*E)*(2*(A+E)+w+12)
def slotBudget (w A E : ℕ) := scalarBudget w A E+20*A+35
def cellBudget (w d A E K : ℕ) := d*slotBudget w A E+16*K+3*w+32

theorem scalar_bound (w q A E : ℕ) : pcount (scan (toBits w 0) (scalar w q E (List.range A))) ≤ scalarBudget w A E := by
  have length_table (is : List ℕ) : (scalar w q E is).length=is.length*E := by
    induction is with
    | nil => simp [scalar]
    | cons i is ih => simpa [scalar,List.flatMap_cons,Nat.succ_mul,Nat.add_comm] using congrArg (E+·) ih
  have h := scan_count (toBits w 0) (scalar w q E (List.range A)) (2*(A+E)+w+2) (by
    intro v hv
    obtain ⟨i,hi,t⟩ := List.mem_flatMap.mp hv
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp t
    have h₁ := List.mem_range.mp hi
    have h₂ := List.mem_range.mp hz
    simp [token,encodeTuple_cons,encodeTuple_nil,powerWord,MultiTapeTM.length_frame];omega)
  simpa [length_table,scalarBudget,Nat.add_assoc] using h

theorem shape_slot (w q A E : ℕ) : (slot w q A E).LoopFree ∧ (slot w q A E).CoinFree := by
  have sc := scan_shape (toBits w 0) (scalar w q E (List.range A))
  have r := cf_rdN (8:Fin 42) 0 2 (A+1)
  have f := cf_frmN (3:Fin 42) 10 A
  have g := cf_frmN (7:Fin 42) 8 A
  refine ⟨⟨lf_rdN ..,trivial,⟨⟨trivial,trivial,lf_frmN ..,sc.1⟩,trivial⟩,lf_frmN ..,trivial,trivial⟩,?_⟩
  have c := sc.2
  simp_all [slot,loadPower,CoinFree,coinFreeB,nop]

theorem slot_count (w q A E : ℕ) : pcount (slot w q A E) ≤ slotBudget w A E := by
  have h := scalar_bound w q A E
  simp only [slot,loadPower,pcount,pcount_rdN,pcount_frmN,nop,slotBudget];omega

theorem slot_iter (w q A E d : ℕ) : (slots w q A E d).LoopFree ∧ (slots w q A E d).CoinFree ∧
    pcount (slots w q A E d)≤d*slotBudget w A E+1 := by
  induction d with
  | zero => simp [slots,nop,pcount,LoopFree,CoinFree,coinFreeB]
  | succ d ih =>
    exact ⟨⟨(shape_slot ..).1,ih.1⟩,SchnorrM.SchnorrImpl.cf_seq (shape_slot ..).2 ih.2.1,by
      have := slot_count w q A E
      simp only [slots,pcount,Nat.succ_mul d];omega⟩

theorem resource (w q d A E K n : ℕ) : (code w q d A E K n).LoopFree ∧ (code w q d A E K n).CoinFree ∧
    pcount (code w q d A E K n)≤n*cellBudget w d A E K+1 := by
  induction n with
  | zero => simp [code,nop,pcount,LoopFree,CoinFree,coinFreeB]
  | succ n ih =>
    have ss := slot_iter w q A E d
    have st := coinFree_putW (4:Fin 42) (toBits w 0)
    have ra := cf_rdN (5:Fin 42) 0 2 (K+1)
    have rb := cf_rdN (6:Fin 42) 0 2 (K+1)
    have mv := cf_mvL (41:Fin 42) 4 w
    refine ⟨⟨⟨trivial,trivial,trivial,loopFree_putW ..,lf_rdN ..,lf_rdN ..⟩,ss.1,lf_mvL ..,ih.1⟩,?_,?_⟩
    · have s := ss.2.1; have c := ih.2.1
      simp_all [code,start,CoinFree,coinFreeB]
    · have h := ss.2.2;have k := ih.2.2
      simp only [code,start,pcount,pcount_putW,length_toBits,pcount_rdN,pcount_mvL,Nat.succ_mul n]
      unfold cellBudget at *;omega

noncomputable def machine (w q d A E K n N : ℕ) := boundedM (code w q d A E K n) N

theorem cost (w q d A E K n N : ℕ) : (machine w q d A E K n N).cost ≤
    (KM+6*3^42*65*241)*(N+n*cellBudget w d A E K+3)^2 := by
  apply (cost_boundedM_le _ (resource ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have h := (resource w q d A E K n).2.2;omega

def request {I : Type} {d : ℕ} {f : Formula I d} (p : Leaf f × Col f) : Request :=
  ⟨leaf f p.1,(column f p.2).1,(column f p.2).2⟩

theorem run_image {I : Type} {d q : ℕ} [Fact q.Prime] {f : Formula I d} (w A E K N : ℕ)
    (pairs : List (Leaf f × Col f)) (h : ∀ p∈pairs,valid d A E K (request p))
    (hn : ((pairs.map request).flatMap serial).length≤N) :
    (machine w q d A E K pairs.length N).run ((pairs.map request).flatMap serial) =
      PMF.pure (ThresholdFormulaImage.imageWords (q := q) w pairs) := by
  let rs := pairs.map request
  have hr : ∀ r∈rs,valid d A E K r := by intro r hr; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr; exact h p hp
  have st (x : List Bool) : inputStore (0:Fin 42) x=store x [] [] [] [] [] := by
    funext j;fin_cases j <;> simp [inputStore,store]
  rw [machine,run_boundedM _ (resource ..).1 (resource ..).2.1,List.take_of_length_le (by omega : ((pairs.map request).flatMap serial).length≤N+1),st]
  have eq := law_code (q := q) w d A E K rs hr [] [] [] [] []
  simpa [rs,ThresholdFormulaImage.imageWords,List.flatMap_map,Function.comp_def,result,request,ThresholdFormulaPath.law] using congrArg PMF.pure eq

end Foundations.ThresholdRuntimeMatrixCost
