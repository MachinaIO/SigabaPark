import Definitions.Def_Foundations_SigmaPacket
import Definitions.Def_Foundations_SigChallengeIDGuard
import Definitions.Def_Foundations_GQCost

/-! Reject malformed packets before using the verdict of an arbitrary Sigma verifier.
The pattern has positive length, so the empty failure value survives normalization. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace Foundations.SigmaClosedGuard
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open LamportCanonU SigChallengeIDGuard ElGamalM MerkleBounds

def tagP (n : ℕ) : Prog 42 :=
  .ifBlank 0 (putW 41 dummy) (putW 1 [true] ⨾ frmL 41 (n+1) [0,1])

theorem shape (n : ℕ) : (tagP n).LoopFree ∧ (tagP n).CoinFree :=
  ⟨⟨loopFree_putW ..,loopFree_putW ..,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_frmL ..)⟩⟩

theorem tag_run (n : ℕ) (w : W) (hw : w.length≤n) :
    (boundedM (tagP n) n).run w = PMF.pure (if w=[] then dummy else encodeTuple [w,[true]]) := by
  rw [run_boundedM _ (shape n).1 (shape n).2, List.take_of_length_le (by omega)]
  by_cases he : w=[]
  · simp [tagP,run_ifBlank,inputStore,he,run_putW]
  · simp only [tagP,run_ifBlank,show inputStore (0 : Fin 42) w 0=w by simp [inputStore],he,ite_false,run_seq,run_putW]
    rw [run_frmL 41 _ _ _ (by decide) (by decide) (by
      intro a ha; simp at ha;rcases ha with rfl|rfl <;> simp [inputStore] <;> omega)]
    simp [inputStore]

noncomputable def machine (p : Pattern) (M : Machine) :=
  (SigmaPacket.machine p []).andThenLin ((boundedM (tagP p.length) p.length).andThenLin
    ((Carry.onFirst M (carryLimit p.length)).andThenLin (finish M.time)))

open Classical in
theorem run (p : Pattern) (M : Machine) (hp : 0<p.length) (w : W) :
    (machine p M).run w = if _ : FitsWord p w then M.run w else PMF.pure [] := by
  classical
  rw [machine,Machine.run_andThenLin,SigmaPacket.run_packet]
  by_cases ok : FitsWord p w
  · have len := SigmaPacket.matches_length _ _ ok
    have ne : w≠[] := by rintro rfl;simp_all
    rw [dite_eq_left ok,PMF.pure_bind,Machine.run_andThenLin,tag_run _ _ len.le,if_neg ne,PMF.pure_bind,
      run_inner M p.length w [true] (by simp) (by simp [encodeTuple_cons,encodeTuple_nil,carryLimit,len];omega),dite_eq_left ok]
    rfl
  · rw [dite_eq_right ok,PMF.pure_bind,Machine.run_andThenLin,tag_run _ [] (by simp),if_pos rfl,
      PMF.pure_bind,dummy,run_inner M p.length [] [] (by simp) (by simp [encodeTuple_cons,encodeTuple_nil,carryLimit]),dite_eq_right ok]
    rfl

theorem deterministic (p : Pattern) (M : Machine) (hm : M.Deterministic) : (machine p M).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ (deterministic_boundedM _ (SigmaPacket.shape ..).2 _)
  apply Carry.deterministic_andThenLin _ _ (deterministic_boundedM _ (shape _).2 _)
  apply Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ hm _)
  apply Kit.deterministic_machineC
  exact SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..) (show finishP.CoinFree from rfl)

def size (i : Pattern × Machine) := i.1.length+i.2.cost

theorem uniform : ∃ C d : ℕ,∀ (p : Pattern) (M : Machine),
    (machine p M).cost ≤ C*(p.length+M.cost+1)^d := by
  let P := Poly size
  have hn : P (fun i => i.1.length) := linear (fun i => by unfold size;omega)
  have hm : P (fun i => i.2.cost) := linear (fun i => by unfold size;omega)
  have ht : P (fun i => i.2.time) := hm.of_le (fun i => by unfold Machine.cost;omega)
  obtain ⟨C,d,h⟩ := SigmaPacket.uniform
  have pre : P (fun i => (SigmaPacket.machine i.1 []).cost) :=
    ((MerkleBounds.const C).mul ((hn.add (MerkleBounds.const 1)).pow d)).of_le (fun i => h i.1 [])
  have tag : P (fun i => (boundedM (tagP i.1.length) i.1.length).cost) := by
    apply Poly.of_le _ (fun i => cost_boundedM_le _ (shape _).1 _)
    simp only [tagP,pcount,pcount_putW,pcount_frmL,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have inner : P (fun i => (Carry.onFirst i.2 (carryLimit i.1.length)).cost) := by
    apply Poly.of_le _ (fun i => Carry.cost_onFirst_le ..)
    unfold Carry.onFirstFactor carryLimit
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have last : P (fun i => (finish i.2.time).cost) := by
    let bound (i : Pattern × Machine) := KM * (2*i.2.time+4 + 2*(8*(i.2.time+2)+2) + finishP.pcount + 2)^2
    have hp : Poly size bound := by
      unfold bound
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
    exact hp.of_le (fun i => cost_parseM_le ([1,2] : List (Fin 42)) (show finishP.LoopFree from ⟨trivial,trivial⟩) _ _)
  have seqP {a b : Pattern × Machine → Machine} (ha : P (fun i => (a i).cost)) (hb : P (fun i => (b i).cost)) :
      P (fun i => ((a i).andThenLin (b i)).cost) :=
    (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  obtain ⟨K,e,g⟩ := seqP pre (seqP tag (seqP inner last))
  exact ⟨K,e,fun p M => g (p,M)⟩

end Foundations.SigmaClosedGuard
