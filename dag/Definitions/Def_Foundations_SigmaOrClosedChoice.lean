import Definitions.Def_Foundations_SigmaOrClosedPublicCost

/-! Dispatch on the tagged witness in a standard Sigma request. The two
branches may have different request lengths, including private-state widths. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaOrClosedChoice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open RSAHashWires RSAHashStages ShamirRoot SigmaParallel MerkleBounds GQCost
abbrev W := List Bool

def padP (n : ℕ) : Prog 42 := putW 2 (List.replicate n false) ⨾ mvL 0 2 n ⨾ mvL 41 0 n
noncomputable def pad (n : ℕ) := boundedM (padP n) n
theorem flags (n : ℕ) : (padP n).LoopFree ∧ (padP n).CoinFree := by
  exact ⟨⟨loopFree_putW ..,lf_mvL ..,lf_mvL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
    (SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (cf_mvL ..))⟩
def padded (n : ℕ) (w : W) := (w++List.replicate n false).take n
theorem pad_run (n : ℕ) (w : W) (hw : w.length≤n) : (pad n).run w=PMF.pure (padded n w) := by
  rw [pad,run_boundedM _ (flags _).1 (flags _).2,List.take_of_length_le (by omega)]
  simp [padP,run_seq,run_putW,run_mvL (by decide : (0:Fin 42)≠2),run_mvL (by decide : (41:Fin 42)≠0),
    inputStore,padded]
def headArg (off : ℕ) := tuple [.take 1 (.drop off .input),.input]
noncomputable def arm (n m : ℕ) (M : Machine) := seq (route [1,n] (.take m (.reg 1))) (stage M)
noncomputable def choose (off l r : ℕ) (L R : Machine) :=
  let n := l+r
  seq (stage (pad n)) (seq (routeN n [] (headArg off))
    (branch (bytes [1,n]) (arm n l L) (arm n r R)))

theorem run (off l r : ℕ) (L R : Machine) (w : W) (b : Bool)
    (size : w.length=if b then l else r) (bit : w[off]?=some b) :
    (choose off l r L R).M.run w=(if b then L else R).run w := by
  let n := l+r
  have le : w.length≤n := by cases b <;> simp_all [n]
  have len : (padded n w).length=n := by simp [padded]
  have restore : (padded n w).take w.length=w := by simp [padded,List.take_take,Nat.min_eq_left le]
  have atBit : (padded n w)[off]?=some b := by
    obtain ⟨small,_⟩ := List.getElem?_eq_some_iff.mp bit
    rw [padded,List.getElem?_take_of_lt (by omega : off<n),List.getElem?_append_left small]
    exact bit
  have tag : ((padded n w).drop off).take 1=[b] := by
    rw [List.take_one,List.head?_drop,atBit];rfl
  have wire : (routeN n [] (headArg off)).M.run (padded n w)=PMF.pure (encodeTuple [[b],padded n w]) := by
    rw [routeN,routing _ _ _ _ len,headArg,eval_tuple]
    simp [eval,tag]
  have cut (m : ℕ) (M : Machine) :
      (arm n m M).M.run (encodeTuple [[b],padded n w])=M.run ((padded n w).take m) := by
    rw [arm,followed _ _ _ _ (route_run [1,n] _ [[b],padded n w] (by simp [len]))]
    rfl
  rw [choose,followed _ _ _ _ (pad_run n w le),followed _ _ _ _ wire,
    branch_run _ _ _ _ (by simp [enc_len,len,n])]
  have head : hd (encodeTuple [[b],padded n w]).tail=b := rfl
  rw [head]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at size ⊢
  · exact (cut r R).trans (congrArg R.run (size ▸ restore))
  · exact (cut l L).trans (congrArg L.run (size ▸ restore))

theorem witnessBit (pw x : W) (b : Bool) (ws : List W) :
    (encodeTuple (pw::(b::x)::ws))[2*pw.length+2]?=some b := by
  rw [encodeTuple_cons]
  have idx : 2*pw.length+2=(Turing.MultiTapeTM.frame pw).length+1 := by rw [length_frame]
  rw [idx,List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left,encodeTuple_cons,frame_cons]
  rfl

structure Input where
  off : ℕ
  l : ℕ
  r : ℕ
  L : Machine
  R : Machine
def size (i : Input) := i.off+i.l+i.r+i.L.cost+i.R.cost
abbrev P := Poly size
theorem uniform : ∃ C d : ℕ,∀ i : Input,(choose i.off i.l i.r i.L i.R).M.cost≤C*(size i+1)^d := by
  have l : P Input.l := linear (fun i => by unfold size;omega)
  have r : P Input.r := linear (fun i => by unfold size;omega)
  have a : P (fun i => i.L.cost) := linear (fun i => by unfold size;omega)
  have b : P (fun i => i.R.cost) := linear (fun i => by unfold size;omega)
  let n := fun i : Input => i.l+i.r
  have hn : P n := l.add r
  have padCost : P (fun i => (pad (n i)).cost) := by
    apply Poly.of_le _ (fun i : Input => cost_boundedM_le _ (flags (n i)).1 _)
    simp only [padP,pcount,pcount_mvL,pcount_putW,List.length_replicate]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have taglen : P (fun i => min 1 (n i-i.off)) := (MerkleBounds.const 1).of_le (fun _ => min_le_left ..)
  have sq : P (fun i => width (n i) [] (headArg i.off)) := by
    simp only [headArg,width,tuple,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have len : P (fun i => bytes [1,n i]) := by
    simp only [bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have armP (m : Input → ℕ) (M : Input → Machine) (hm : P m) (hM : P (fun i => (M i).cost)) :
      P (fun i => (arm (n i) (m i) (M i)).bound) := by
    have x : P (fun i => min (m i) (n i)) := hm.of_le (fun _ => min_le_left ..)
    exact sqStage (rt _ _ len x) hM
  have full := sqStage (z:=size) (a:=fun i => stage (pad (n i))) (b:=fun i => seq (routeN (n i) [] (headArg i.off))
    (branch (bytes [1,n i]) (arm (n i) i.l i.L) (arm (n i) i.r i.R))) padCost
    (sqStage (wire hn sq) (GQExtractCost.branchP len (armP _ _ l a) (armP _ _ r b)))
  exact full.of_le (fun _ => Stage.cost _)
end Foundations.SigmaOrClosedChoice
