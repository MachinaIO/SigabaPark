import Definitions.Def_Foundations_ThresholdVESSFullTape
import Definitions.Def_Foundations_ThresholdVESSLinearCost

/-! Uniform end-to-end cost of simulating a complete native dealer board.
The bound includes parsing the actual commitment and ciphertext frames,
forming all proof statements and all finite-precision response arithmetic. -/
set_option maxHeartbeats 2000000
namespace Foundations.ThresholdVESSFullCost
open SigabaNeo SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot MerkleBounds GQCost
open ThresholdVESSSimSchedule ThresholdVESSNormalize ThresholdVESSRawWires ThresholdVESSFullTape
structure Inputs where
  q : ℕ
  P : ℕ
  N : ℕ
  k : ℕ
  d : ℕ
  w : ℕ
  b : ℕ
  t : ℕ
  [prime : Fact q.Prime]
  x : Fin N → ZMod q
attribute [instance] Inputs.prime
def size (i : Inputs) := i.N*i.d+i.N+i.k+i.w+i.b+i.t
def sourceN (i : Inputs) := count (Source i.N i.k i.d)
def targetN (i : Inputs) := count (Target i.N i.d)
def coordN (i : Inputs) := count (Coord i.N i.d)

theorem width_collect (i : Inputs) :
    let ks := rawWidths i.N i.k i.d i.w i.b
    width (bytes ks) ks (collect i.N i.k i.d i.w)≤2*(sourceN i*i.w)+1 := by
  let ks := rawWidths i.N i.k i.d i.w i.b
  have each (j : Source i.N i.k i.d) : width (bytes ks) ks (source i.w j)≤ i.w := by
    rcases j with _|j|j
    · rfl
    · exact Nat.min_le_left _ _
    · rfl
  let es := List.ofFn fun a : Fin (sourceN i) => source i.w ((idx _).symm a)
  have h := ThresholdVESSLinearCost.cat_bound (bytes ks) ks es i.w (by intro e he;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he;exact each _)
  simp only [es,List.length_ofFn] at h
  dsimp only [ks] at h
  unfold collect
  simp only [tuple,width,List.length_nil,Nat.add_zero]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 1

theorem width_delivery (i : Inputs) :
    let ks := countWords i.N i.d i.w::rawWidths i.N i.k i.d i.w i.b
    width (bytes ks) ks (deliver i.N i.d i.w)≤(2*i.b+1)+2*(2*(coordN i*i.w)+1) := by
  let ks := countWords i.N i.d i.w::rawWidths i.N i.k i.d i.w i.b
  have h (b : Bool) : width (bytes ks) ks (side i.N i.d i.w b)≤coordN i*i.w := by
    unfold side
    apply (ThresholdVESSLinearCost.cat_bound _ _ _ i.w ?_).trans_eq (by simp [coordN])
    intro e he;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he;rfl
  have h0 := h false
  have h1 := h true
  change 2*i.b+1+(2*width (bytes ks) ks (side _ _ _ true)+1+(2*width (bytes ks) ks (side _ _ _ false)+1+0))≤_
  omega

theorem uniform : ∃ K a : ℕ,∀ i : Inputs,(fullTape i.P i.k i.d i.w i.b i.t i.x).cost≤K*(size i+1)^a := by
  change Poly size _
  have n : Poly size Inputs.N := linear (by intro i;unfold size;omega)
  have nd : Poly size (fun i => i.N*i.d) := linear (by intro i;unfold size;omega)
  have k : Poly size Inputs.k := linear (by intro i;unfold size;omega)
  have w : Poly size Inputs.w := linear (by intro i;unfold size;omega)
  have b : Poly size Inputs.b := linear (by intro i;unfold size;omega)
  have t : Poly size Inputs.t := linear (by intro i;unfold size;omega)
  have src : Poly size sourceN := by
    unfold sourceN Source count ThresholdVESSBoardTape.Job
    simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,←Nat.mul_assoc]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have co : Poly size coordN := by
    unfold coordN Coord Branch Bit count
    simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have tgt : Poly size targetN := by
    unfold targetN Target count;rw [show (fun i : Inputs => Fintype.card (Bool × Coord i.N i.d))=fun i => 2*coordN i by funext i;simp [coordN,count]]
    exact (MerkleBounds.const 2).mul co
  let Z := fun i : Inputs => (⟨i.q,i.P,targetN i,sourceN i,i.w,i.b,form (d:=i.d) (k:=i.k) i.x⟩ : ThresholdVESSLinearCost.Inputs)
  have zsize : Poly size (ThresholdVESSLinearCost.size ∘ Z) := ((tgt.add src).add w).add b
  obtain ⟨K,a,h⟩ := ThresholdVESSLinearCost.uniform
  have matrix : Poly size (fun i => (ThresholdVESSLinearTape.machine i.P i.w i.b (form (d:=i.d) (k:=i.k) i.x)).cost) :=
    ((MerkleBounds.const K).mul ((zsize.add (MerkleBounds.const 1)).pow a)).of_le (fun i => h (Z i))
  have raw : Poly size (fun i => bytes (rawWidths i.N i.k i.d i.w i.b)) := by
    simp only [rawWidths,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,←Nat.mul_assoc]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have prefixP : Poly size (fun i => (preprocess i.P i.k i.d i.w i.b i.x).bound) := by
    apply sqStage (sv _ _ _ raw ?_ matrix) (rt _ _ ?_ ?_)
    · exact (((MerkleBounds.const 2).mul (src.mul w)).add (MerkleBounds.const 1)).of_le width_collect
    · have e (ks : List ℕ) (v : ℕ) : bytes (v::ks)=2*v+1+bytes ks := by simp [bytes];omega
      simp only [e,countWords]
      change Poly size (fun i => 2*(targetN i*(2*i.w+1))+1+bytes (rawWidths i.N i.k i.d i.w i.b))
      exact ((((MerkleBounds.const 2).mul (tgt.mul (((MerkleBounds.const 2).mul w).add (MerkleBounds.const 1)))).add (MerkleBounds.const 1)).add raw)
    · apply Poly.of_le _ width_delivery
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨J,e,hj⟩ := ThresholdVESSSimSchedule.cost
  have sim : Poly size (fun i => (machine i.q i.P i.N i.d i.w i.b i.t).cost) :=
    ((MerkleBounds.const J).mul ((((((nd.add n).add w).add b).add t).add (MerkleBounds.const 1)).pow e)).of_le (fun i => hj ..)
  exact GenericThresholdSig.KeyGenTape.seqCost (prefixP.of_le (fun _ => Stage.cost _)) sim

end Foundations.ThresholdVESSFullCost
