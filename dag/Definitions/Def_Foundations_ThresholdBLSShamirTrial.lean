import Definitions.Def_Foundations_ThresholdBLSFlatRosterHost
import Definitions.Def_Foundations_ThresholdBLSGroupedTrial

/-! The original Shamir trial at the selected dimensions, with the public view and each
adaptive reply expressed in the book's flat serialization. -/
namespace Foundations.ThresholdBLSShamirTrial
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing ThresholdBLSLinear ThresholdBLSSource ThresholdBLSSecurity ThresholdBLSOracle
open ThresholdBLSShamirShape ThresholdBLSSelectedArithmetic ThresholdBLSChoiceKernel Probability.PMF
variable (P : Certified.Params) {M : Type} [Fintype M] [DecidableEq M] (code : M ↪ W) (A : Adversary) (cap : Limits)
noncomputable def sourceView (c : Choice) (k : BLSGroupROM.Scalar P) (r : Fin c.d → F P) :=
  let sh := fun j : Fin c.n => matrix P c.n c.d ⟨j,0⟩ (field P k,r)
  ThresholdBLSSource.view P c.state (P.val.g2 k.val) c.coalition (fun j => P.val.g2 (sh j).val) (fun j => sh j)
noncomputable def play (c : Choice) (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) (Q : ℕ) (r : Fin c.d → F P) :=
  let sh := fun j : Fin c.n => matrix P c.n c.d ⟨j,0⟩ (field P k,r)
  (A.attack.runWith (real P code (fun ss : Fin c.n → W => encodeTuple (List.ofFn ss)) sh (field P ∘ H) Q)
    (sourceView P c k r) []).map (fun z => BLSForgery.finish P code k H z.1 z.2)
noncomputable def trial (raw : W) (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) (Q : ℕ) :=
  (parse cap raw).elim (PMF.pure none) fun c =>
    if c.d<c.n ∧ c.n<P.val.q ∧ c.coalition.card≤c.d then
      (uniformOfFintype (Fin c.d → F P)).bind (play P code A c k H Q) else PMF.pure none
theorem honest (x : W) (Q : ℕ) : ThresholdBLSShamirSource.experiment P code A cap x Q=
    (BLSGroupROM.uniformScalar P).bind (fun k => (pi (fun _ : M => BLSGroupROM.uniformScalar P)).bind
      (fun H => (A.select.run x).bind fun raw => trial P code A cap raw k H Q)) := by
  rw [ThresholdBLSShamirSource.experiment,start,PMF.bind_map]
  symm;rw [ThresholdBLSFixedGame.commute]
  apply congrArg (PMF.bind _);funext raw
  cases hc : parse cap raw with
  | none => simp [trial,hc]
  | some c =>
    by_cases h : c.d<c.n ∧ c.n<P.val.q
    · by_cases small : c.coalition.card≤c.d
      · have good := And.intro h.1 (And.intro h.2 small)
        simp only [trial,hc,Option.elim_some,Option.elim'_some,Function.comp_apply,if_pos good,
          ThresholdBLSShamirSource.round,dif_pos h,if_neg (Nat.not_lt.mpr small)]
        unfold game
        apply congrArg (PMF.bind _);funext k
        apply congrArg (PMF.bind _);funext H
        rw [PMF.map_bind]
        apply congrArg (PMF.bind _);funext r
        simp only [play,sourceView,matrix_at P _ h.1 h.2];rfl
      · have bad : ¬(c.d<c.n ∧ c.n<P.val.q ∧ c.coalition.card≤c.d) := fun w => small w.2.2
        simp [trial,hc,ThresholdBLSShamirSource.round,h,bad,small,Nat.lt_of_not_ge small]
    · have bad : ¬(c.d<c.n ∧ c.n<P.val.q ∧ c.coalition.card≤c.d) := fun w => h ⟨w.1,w.2.1⟩
      simp [trial,hc,ThresholdBLSShamirSource.round,h,bad]

noncomputable def flatRecord (c : Choice) (hd : c.d≤cap.dimension) (u r : Fin cap.dimension → F P) (k : BLSGroupROM.Scalar P) :=
  ThresholdBLSRosterHandler.privateRecord (shape P cap) (one c.n c.d) (matrix P c.n c.d)
    (ThresholdBLSRectangularKernel.restrict hd u) (ThresholdBLSRectangularKernel.restrict hd r)
    (sourceView P c k (ThresholdBLSRectangularKernel.restrict hd r+field P k • ThresholdBLSRectangularKernel.restrict hd u))
theorem normalize (c : Choice) (hd : c.d≤cap.dimension) (u r : Fin cap.dimension → F P) (k : BLSGroupROM.Scalar P)
    (hidden : ∀ j : ThresholdBLSSelection.Row (one c.n c.d),j.1∈c.coalition →
      matrix P c.n c.d j (1,ThresholdBLSRectangularKernel.restrict hd u)=0) (B : ℕ)
    (fit : (ThresholdBLSSelectedView.groupedRecord (shape P cap) c hd u r (field P k)).length≤B) :
    (ThresholdBLSFlatView.machine B).M.run (ThresholdBLSSelectedView.groupedRecord (shape P cap) c hd u r (field P k))=
      PMF.pure (flatRecord P cap c hd u r k) := by
  let i := shape P cap
  let z := ThresholdBLSRectangularKernel.restrict hd r+field P k • ThresholdBLSRectangularKernel.restrict hd u
  let sh := fun j => matrix P c.n c.d j (field P k,z)
  let pubs := List.ofFn (fun j : Fin c.n => P.val.g2 (sh ⟨j,0⟩).val)
  let secs := List.ofFn (fun j : Fin c.n => if j∈c.coalition then toBits (P.val.q.log2+1) (sh ⟨j,0⟩).val else [])
  have hv := ThresholdBLSGroupedTrial.public_eq i c hd u r k hidden
  have source : ThresholdBLSSelectedView.view i c hd u r (field P k)=encodeTuple [c.state,P.val.g2 k.val,
      encodeTuple (pubs.map (fun y => encodeTuple [y])),encodeTuple (secs.map (fun y => encodeTuple [y]))] := by
    rw [hv]
    simp [ThresholdBLSGroupedSource.view,ThresholdBLSGroupedSource.rows,ThresholdBLSSpan.rows,shape,ThresholdBLSShamirShape.singleton,
      ThresholdBLSShamirShape.words,pubs,secs,sh,z,i,localVector,Function.comp_def,dite_eq_ite,Finset.mem_filter]
    apply congrArg encodeTuple
    simp only [List.cons.injEq,true_and,and_true]
    apply congrArg encodeTuple
    apply congrArg List.ofFn
    funext j
    by_cases yes : j∈c.coalition
    · have mem : (⟨j,0⟩ : ThresholdBLSSelection.Row (one c.n c.d))∈(Finset.univ.filter (fun e => e.1∈c.coalition)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩
      simp [mem,yes]
    · have mem : (⟨j,0⟩ : ThresholdBLSSelection.Row (one c.n c.d))∉(Finset.univ.filter (fun e => e.1∈c.coalition)) :=
        fun h => yes (Finset.mem_filter.mp h).2
      simp [mem,yes]
  have flat : sourceView P c k z=encodeTuple [c.state,P.val.g2 k.val,encodeTuple pubs,encodeTuple secs] := by
    unfold sourceView ThresholdBLSSource.view
    congr 2
  unfold ThresholdBLSSelectedView.groupedRecord ThresholdBLSRosterHandler.privateRecord ThresholdBLSScheduledReply.record at fit ⊢
  rw [source] at fit ⊢
  unfold flatRecord ThresholdBLSRosterHandler.privateRecord ThresholdBLSScheduledReply.record
  rw [flat]
  exact ThresholdBLSFlatView.run B _ _ c.state _ pubs secs fit

noncomputable def process (I : Machine) (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) (Q : ℕ) (state : W) :=
  (ThresholdBLSFlatRosterHost.process (shape P cap) code I A.attack (field P k) (field P ∘ H) Q state).map
    (fun z => BLSForgery.finish P code k H z.1 z.2)
theorem played (c : Choice) (hn : c.n≤cap.roster) (hd : c.d≤cap.dimension) (u r : Fin cap.dimension → F P)
    (k : BLSGroupROM.Scalar P) (H : M → BLSGroupROM.Scalar P) (Q : ℕ) (I : Machine)
    (fit : (flatRecord P cap c hd u r k).length≤I.time) :
    process P code A cap I k H Q (flatRecord P cap c hd u r k)=play P code A c k H Q
      (ThresholdBLSRectangularKernel.restrict hd r+field P k • ThresholdBLSRectangularKernel.restrict hd u) := by
  unfold process flatRecord
  rw [ThresholdBLSFlatRosterHost.transcript _ _ _ _ _ _ _ _ _ _ _ hn
    (by simpa [ThresholdBLSGroupReply.length_order,one,List.ofFn_const,shape] using hn) fit];rfl
end Foundations.ThresholdBLSShamirTrial
