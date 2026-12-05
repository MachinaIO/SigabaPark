import Definitions.Def_Foundations_ThresholdVESSFullCost
import Definitions.Def_Foundations_ThresholdVESSDistributed
import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameCost

/-! Distributed VESS transcript simulation on a single bounded tape.
Each dealer supplies its original board, public keys and challenge. All
boards reuse the proof simulator and each invocation draws fresh coins. -/
namespace Foundations.ThresholdVESSDealerBatch
open SigabaNeo Cslib Cslib.Probability MerkleBounds ThresholdVESSFullTape
open ThresholdVESSFullCost (Inputs)
open scoped ENNReal
abbrev Word := List Bool

theorem sequence {α : Type} (real ideal : α → PMF Word) (δ : ℝ≥0∞)
    (one : ∀ a, CloseTo (real a) (ideal a) δ) (boards : List α) :
    CloseTo (Threshold.seqPMF (boards.map real)) (Threshold.seqPMF (boards.map ideal)) (boards.length*δ) := by
  induction boards with
  | nil => simpa [Threshold.seqPMF] using CloseTo.refl (PMF.pure ([] : List Word))
  | cons a as ih =>
    change CloseTo ((real a).bind _) ((ideal a).bind _) _
    simpa only [Threshold.seqPMF,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using
      (one a).bind (fun v _ => ih.map (List.cons v))

structure Budget where
  simulator : Inputs
  length : ℕ
  dealers : ℕ
  observer : Machine

def size (i : Budget) := ThresholdVESSFullCost.size i.simulator+i.length+i.dealers+i.observer.cost
noncomputable def batch (i : Budget) :=
  let s := i.simulator
  GenericThresholdSig.MapTape.applyAll (fullTape s.P s.k s.d s.w s.b s.t s.x) i.observer i.length i.dealers

theorem cost : ∃ K e : ℕ,∀ i : Budget,(batch i).cost≤K*(size i+1)^e := by
  obtain ⟨K,e,h⟩ := ThresholdVESSFullCost.uniform
  have hs : Poly size (fun i => ThresholdVESSFullCost.size i.simulator) := linear fun i => by unfold size;omega
  have hm := ((const K).mul ((hs.add (const 1)).pow e)).of_le (fun i => h i.simulator)
  exact GenericThresholdSig.BlameTape.map_cost hm (linear fun i => by unfold size;omega)
    (linear fun i => by unfold size;omega) (linear fun i => by unfold size;omega)

variable {q P N k d : ℕ} [Fact q.Prime] [NeZero P] (H : Subgroup (ZMod P)ˣ)
  [Module (ZMod q) (Additive H)] [Fintype (Additive H)]
variable (g : Additive H) (pk : Fin N → Additive H) (x : Fin N → ZMod q)
abbrev Board := ThresholdVESSBitPlan.Board (Additive H) N k d
abbrev Slot := Board (N:=N) (k:=k) (d:=d) H × ZMod q

def packet (w b : ℕ) (z : Slot (N:=N) (k:=k) (d:=d) H (q:=q)) :=
  encodeTuple (ThresholdVESSRawWires.fields H g pk z.1 w b z.2)
noncomputable def ideal (w b : ℕ) (z : Slot (N:=N) (k:=k) (d:=d) H (q:=q)) :=
  (ThresholdVESSSigma.simulate g pk x z.1 z.2).map (ThresholdVESSSimLaw.output H g pk x z.1 w b z.2)

theorem distributed (w b t L : ℕ) (hw : 2*P≤2^w) (hn : 1<P) (hb : 2*q≤2^b)
    (boards : List (Slot (N:=N) (k:=k) (d:=d) H (q:=q))) (observer : Machine)
    (fit : (encodeTuple (boards.map (packet H g pk w b))).length≤L) :
    CloseTo ((batch ⟨⟨q,P,N,k,d,w,b,t,x⟩,L,boards.length,observer⟩).run
      (encodeTuple (boards.map (packet H g pk w b))))
      ((Threshold.seqPMF (boards.map (ideal H g pk x w b))).bind (fun ws => observer.run (encodeTuple ws)))
      (boards.length*((3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t))) := by
  have hr := GenericThresholdSig.MapTape.applyAll_run (fullTape P k d w b t x) observer _ L fit
  rw [List.length_map] at hr
  rw [batch,hr,List.map_map]
  apply CloseTo.bind_left
  let δ : ℝ≥0∞ := (3*(N*d)+N : ℕ)*((q:ℝ≥0∞)/2^t)
  have h (z : Slot (N:=N) (k:=k) (d:=d) H (q:=q)) : CloseTo ((fullTape P k d w b t x).run (packet H g pk w b z)) (ideal H g pk x w b z) δ := by
    exact ThresholdVESSFullTape.close H g pk x z.1 w b t hw hn hb z.2
  exact sequence ((fullTape P k d w b t x).run ∘ packet H g pk w b) (ideal H g pk x w b) δ h boards

end Foundations.ThresholdVESSDealerBatch
