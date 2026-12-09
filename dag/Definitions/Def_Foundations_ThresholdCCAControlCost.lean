import Definitions.Def_Foundations_ThresholdCCAOpenAssembly
import Definitions.Def_Foundations_ThresholdForwardMachine

/-! # Uniform clock and control bounds for the five compiled CCA ports -/
namespace Foundations.ThresholdCCAControlCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MRoutine GGMHM EtMR CSM MerkleBounds
open ThresholdCCAPorts (Data)
open ThresholdCCAPortRouting (Port)
variable {ι : Type} {z : ι → ℕ} {Mc : ι → Machine}

structure Sized (H : ∀ i,Port (Mc i)) : Prop where
  time : Poly z (fun i => (H i).time)
  states : Poly z (fun i => Fintype.card (H i).State)

private theorem take {T : ι → ℕ} (h : Poly z T) : Poly z (fun i => takeTime (T i)) :=
  ((((const 2).mul h).add (const 4)).add (h.add (const 1))).add (const 6)

theorem branch {T B : ι → ℕ} (P : ι → Prog 42) (yes no : ∀ i,Port (Mc i))
    (t : Poly z T) (b : Poly z B) (p : Poly z (fun i => (P i).pcount)) (lf : ∀ i,(P i).LoopFree)
    (y : Sized (z:=z) yes) (n : Sized (z:=z) no) :
    Sized (z:=z) (fun i => ThresholdCCAPortRouting.branch (Mc i) (T i) (B i) (P i) (yes i) (no i)) := by
  have g := p.mul (((const 2).mul (b.add p)).add (const 5))
  have bound (i : ι) := ThresholdCCABranch.bounds (Mc i) (T i) (B i) (yes i).time (no i).time (P i) (lf i)
    (yes i).machine (no i).machine
  refine ⟨((((((take t).add g).add ((const 2).mul b)).add y.time).add n.time).add (const 12)).of_le (fun i => (bound i).1),?_⟩
  apply (((((((const 2).mul t).add ((const 60).mul p)).add y.states).add n.states).add (const 80))).of_le
  intro i
  let H := ThresholdCCAPortRouting.branch (Mc i) (T i) (B i) (P i) (yes i) (no i)
  change Fintype.card H.State≤_
  rw [Fintype.card_eq_nat_card]
  have step := (bound i).2
  rw [Fintype.card_eq_nat_card] at step
  rw [Fintype.card_eq_nat_card (α := (yes i).State),Fintype.card_eq_nat_card (α := (no i).State)]
  exact step

theorem localPort {T B : ι → ℕ} (P : ι → Prog 42) (t : Poly z T) (b : Poly z B)
    (p : Poly z (fun i => (P i).pcount)) (lf : ∀ i,(P i).LoopFree) :
    Sized (z:=z) (fun i => ThresholdPaddedPort.routine 2 (Mc i) (T i) (B i) (P i)) := by
  have s := p.add (const 3)
  have h (i : ι) := ThresholdPaddedPort.resources 2 (Mc i) (T i) (B i) (P i) (lf i)
  exact ⟨((take t).add (s.mul (((const 2).mul (b.add s)).add (const 5)))).of_le (fun i => (h i).1),
    ((((const 2).mul t).add (const 10)).add ((const 60).mul s)).of_le (fun i => (h i).2)⟩

theorem stopped : Sized (z:=z) (fun i => ThresholdCCAPortRouting.halt (Mc i)) := by
  refine ⟨const 1,(const 1).of_le ?_⟩
  intro i;rw [←Nat.card_eq_fintype_card];change Nat.card Unit≤1;simp

theorem guarded (p : ι → ThresholdDec.Params) (enc : Bool) {T B K : ι → ℕ} (yes : ∀ i,Port (Mc i))
    (t : Poly z T) (b : Poly z B) (k : Poly z K) (y : Sized (z:=z) yes) :
    Sized (z:=z) (fun i => ThresholdCCAPortRouting.guarded (p i) enc (Mc i) (T i) (B i) (K i) (yes i)) := by
  have j := (((const 1000).mul (b.add (const 1))).add (k.mul (((const 8).mul (((const 2).mul b).add (const 7))).add (const 8)))).of_le
    (fun i => (ThresholdCCAJournalGate.bounds enc (B i) (K i)).2.2)
  have rq := ((((t.add (const 1)).pow 2).mul (((const 36).mul t).add (const 27))).add (const 55)).of_le
    (fun i => (ThresholdCCARequestGate.bounds (p i) enc (T i)).2.2)
  exact branch _ _ _ t b rq (fun i => (ThresholdCCARequestGate.bounds ..).1)
    (branch _ _ _ t b j (fun i => (ThresholdCCAJournalGate.bounds ..).1) y stopped) stopped

theorem opening (p : ι → ThresholdDec.Params) (cap : ι → ℕ) {T B K : ι → ℕ} (yes : ∀ i,Port (Mc i))
    (t : Poly z T) (b : Poly z B) (k : Poly z K) (n : Poly z (fun i => (p i).n)) (c : Poly z cap) (y : Sized (z:=z) yes) :
    Sized (z:=z) (fun i => ThresholdCCAPortRouting.opening (p i) (cap i) (Mc i) (T i) (B i) (K i) (yes i)) := by
  have v := (((const 100).mul (t.add (const 1))).add (n.mul ((const 20).mul ((t.add c).add (const 1))))).of_le
    (fun i => (ThresholdCCAVectorGate.bounds (T i) (p i).n (cap i)).2.2)
  have cnt : Poly z (fun i => (putW (1:Fin 42) (ThresholdCCAPortRouting.nullVector (p i).n)).pcount) := by
    apply (n.add (const 2)).of_le;intro i
    simp [pcount_putW,ThresholdCCAPortRouting.nullVector,GGM.length_encodeTuple']
  exact guarded p false _ t b k (branch _ _ _ t b v (fun i => (ThresholdCCAVectorGate.bounds ..).1) y
    (localPort _ t b cnt (fun i => loopFree_putW ..)))

theorem exchange (D : ι → Data) (enc : Bool) (t : Poly z (fun i => (D i).T))
    (width : Poly z (fun i => nn (D i).C)) (m : Poly z (fun i => (D i).M.cost))
    (n : Poly z (fun i => (D i).N.cost)) (u : Poly z (fun i => (D i).U.cost)) (v : Poly z (fun i => (D i).V.cost)) :
    Sized (z:=z) (fun i => if enc then (D i).encPort else (D i).decPort) := by
  have clock := ((const 4).mul width).add (const 4)
  cases enc with
  | true =>
    let y := (t.add ((clock.add m).add n)).add (const 1)
    have h (i : ι) := ThresholdCCAChallengePort.resources (D i).C (D i).p (D i).b (D i).sharing (D i).cipher
      (D i).B (D i).k (D i).T (D i).j (D i).outer (D i).Mc (D i).mPad (D i).nPad
    exact ⟨((const 1000000).mul (y.pow 2)).of_le (fun i => (h i).1),((const 1000000).mul (y.pow 2)).of_le (fun i => (h i).2)⟩
  | false =>
    let y := (t.add ((clock.add u).add v)).add (const 1)
    have h (i : ι) :=
      let X := D i
      let w := X.T+(4*nn X.C+4+X.U.cost+X.V.cost)+1
      RedJointCost.exchange X.C PKE.decOp X.Mc X.U X.V X.uPad X.vPad X.T X.B (4*nn X.C+4+X.U.cost+X.V.cost)
        w false (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega) (by unfold w;omega)
    exact ⟨((const 1000000).mul (y.pow 2)).of_le (fun i => (h i).1),((const 1000000).mul (y.pow 2)).of_le (fun i => (h i).2)⟩

end Foundations.ThresholdCCAControlCost
