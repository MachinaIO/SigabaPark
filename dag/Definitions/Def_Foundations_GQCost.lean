import Definitions.Def_Foundations_GQTape

/-! # Uniform GQ tape-machine costs
The four size coordinates are modulus width minus one, exponent width,
challenge width and statistical precision. Costs include every routing
program, modular arithmetic stage and bounded rejection attempt. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
namespace Foundations.GQCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo RSAHashStages RSAHashWires ShamirRoot GQTape MerkleBounds
structure Args where
  w : ℕ
  e : ℕ
  b : ℕ
  s : ℕ
def size (i : Args) := i.w+i.e+i.b+i.s
abbrev P := Poly size
abbrev L (i : Args) := i.w+1
theorem coord : P Args.w ∧ P Args.e ∧ P Args.b ∧ P Args.s := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply linear;intro i;unfold size;omega

section
variable {ι : Type} {z : ι → ℕ}
theorem sqStage {a b : ι → Stage} (ha : Poly z (fun i => (a i).bound)) (hb : Poly z (fun i => (b i).bound)) :
    Poly z (fun i => (ShamirRoot.seq (a i) (b i)).bound) :=
  ((MerkleBounds.const 500000).mul ha).mul hb

theorem wire {f g : ι → ℕ} (hf : Poly z f) (hg : Poly z g) : Poly z (fun i => RSAHashWires.bound (f i) (g i)) := by
  unfold RSAHashWires.bound NaorCommitment.Tapes.compiledBound NumberKit.progClock NumberKit.primTime
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem rt (ks : ι → List ℕ) (e : ι → Expr)
    (hn : Poly z (fun i => bytes (ks i))) (hw : Poly z (fun i => width (bytes (ks i)) (ks i) (e i))) :
    Poly z (fun i => (route (ks i) (e i)).bound) := wire hn hw

theorem sv (ks : ι → List ℕ) (e : ι → Expr) (a : ι → Stage)
    (hn : Poly z (fun i => bytes (ks i))) (hw : Poly z (fun i => width (bytes (ks i)) (ks i) (e i)))
    (ha : Poly z (fun i => (a i).bound)) : Poly z (fun i => (save (ks i) (e i) (a i)).bound) := by
  have hfull := (((MerkleBounds.const 2).mul hw).add (MerkleBounds.const 1)).add hn
  apply sqStage (rt ks (fun i => .cat (.framed (e i)) .input) hn hfull)
  exact (((MerkleBounds.const 4).mul hfull).add (MerkleBounds.const 15921400)).mul ha

end

theorem sample_bound : P (fun i => (sample i.w i.s).bound) := by
  obtain ⟨k,d,h⟩ := GQSample.cost_uniform
  have hn := ((coord.1.add (MerkleBounds.const 1)).add coord.2.2.2).add (MerkleBounds.const 1)
  apply ((MerkleBounds.const k).mul (hn.pow d)).of_le
  exact fun i => h (i.w+1) i.s (by omega)

section
variable {ι : Type} {z : ι → ℕ}
theorem power_bound {f g : ι → ℕ} (hf : Poly z f) (hg : Poly z g) : Poly z (fun i => (powStage (f i) (g i)).bound) := by
  unfold powStage ShamirRoot.seq unbox AccumulatorBinding.unboxBound
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem signed_bound {f g : ι → ℕ} (hf : Poly z f) (hg : Poly z g) :
    Poly z (fun i => (ShamirRoot.seq (signed (f i) (g i)) (unbox (f i))).bound) := by
  unfold ShamirRoot.seq signed unbox AccumulatorBinding.unboxBound AccumulatorSignedPower.bound
    AccumulatorSignedPower.fullCap Carry.onFirstFactor BezoutInverseMachine.bound
    BezoutInverseMachine.states BezoutInverseMachine.width BezoutInverseMachine.count
  dsimp only
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem cmp_bound {f : ι → ℕ} (hf : Poly z f) : Poly z (fun i => (compareWords (f i)).bound) := by
  change Poly z (fun i => HashAuthMachine.stageCost (f i))
  unfold HashAuthMachine.stageCost
  with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

end

theorem commitP : P (fun i => (commit i.w i.e i.s).bound) := by
  obtain ⟨hw,he,hb,hs⟩ := coord
  have hL : P L := hw.add (MerkleBounds.const 1)
  unfold commit
  apply sqStage (sv _ _ _ ?_ ?_ sample_bound) (sqStage (sv _ _ _ ?_ ?_ (power_bound hL he)) (rt _ _ ?_ ?_))
  all_goals simp only [bytes,width,powArg,pairArg,signedArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem reconP : P (fun i => (reconstruct (L i) i.e i.b).bound) := by
  obtain ⟨hw,he,hb,hs⟩ := coord
  have hL : P L := hw.add (MerkleBounds.const 1)
  unfold reconstruct
  apply sqStage (sv _ _ _ ?_ ?_ (power_bound hL he)) (sqStage (sv _ _ _ ?_ ?_ (signed_bound hL hb)) (rt _ _ ?_ ?_))
  all_goals simp only [bytes,width,powArg,pairArg,signedArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem simP : P (fun i => (simulate i.w i.e i.b i.s).bound) := by
  obtain ⟨hw,he,hb,hs⟩ := coord
  have hL : P L := hw.add (MerkleBounds.const 1)
  unfold simulate
  apply sqStage (sv _ _ _ ?_ ?_ sample_bound) reconP
  all_goals simp only [bytes,width,powArg,pairArg,signedArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem verP : P (fun i => (verify (L i) i.e i.b).bound) := by
  obtain ⟨hw,he,hb,hs⟩ := coord
  have hL : P L := hw.add (MerkleBounds.const 1)
  unfold verify
  apply sqStage (sv _ _ _ ?_ ?_ (power_bound hL he)) (sqStage (sv _ _ _ ?_ ?_ (power_bound hL hb)) (sqStage (rt _ _ ?_ ?_) (cmp_bound hL)))
  all_goals simp only [bytes,width,powArg,pairArg,signedArg,tuple,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow

theorem uniform : ∃ K d : ℕ, ∀ i : Args,
    (commit i.w i.e i.s).M.cost + (powStage (L i) i.b).M.cost + (verify (L i) i.e i.b).M.cost + (simulate i.w i.e i.b i.s).M.cost ≤ K*(size i+1)^d := by
  have h := ((commitP.add (power_bound (coord.1.add (MerkleBounds.const 1)) coord.2.2.1)).add verP).add simP
  exact h.of_le (fun i => Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Stage.cost _) (Stage.cost _)) (Stage.cost _)) (Stage.cost _))
end Foundations.GQCost
