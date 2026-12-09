import Definitions.Def_Foundations_SubsetSumQueryLoop
import Definitions.Def_Foundations_SubsetSumGuessMachine

/-! Finite-coin average of bounded full inverters. Fixing the random
choices gives an explicit deterministic machine, with the same size and
clock bounds for every fixing. Public instances remain runtime inputs. -/
namespace Foundations.SubsetSumCompiled
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability.PMF Cslib.Crypto Cslib.Crypto.GoldreichLevin
open SubsetSumProjection SubsetSumDecoder SubsetSumUnits SubsetSumDyadic SubsetSumDecoderExperiment
open scoped BigOperators
variable {n q : ℕ} [NeZero q]
def enc (w : ℕ) (v : Instance n q) := SubsetSumJobs.words w (SubsetSumQueryLoop.fields v)
def response (A : Machine) (w : ℕ) (u : BitString A.time) (v : Instance n q) :=
  decide (SubsetSumReplay.output A (List.ofFn u) (enc w v)=[true])
theorem observable (A : Machine) (w : ℕ) (v : Instance n q) :
    observe (uniformOfFintype (BitString A.time)) (response A w) v =
      (A.run (enc w v)).map (fun x => decide (x=[true])) := by
  rw [SubsetSumReplay.average]
  change _ = (((uniformOfFintype (BitString A.time)).map List.ofFn).map _).map _
  rw [PMF.map_comp,PMF.map_comp]
  rfl

noncomputable def machine (w : ℕ) (A : Machine) (k : ℕ) (c : Coins n q (BitString A.time))
    (flip : Bool) (masks : Fin k → BitString n) :=
  let M := SubsetSumGuessMachine.machine A (List.ofFn c.2.2.2) c.2.1 flip
  SubsetSumQueryLoop.machine M w masks (2*c.1.val+c.2.1.toNat) c.2.2.1

theorem law (w : ℕ) (hw : 2*q≤2^w) (A : Machine) (k : ℕ) (c : Coins n q (BitString A.time))
    (flip : Bool) (masks : Fin k → BitString n) (v : Instance n q) :
    (machine w A k c flip masks).run (enc w v) = PMF.pure (List.ofFn
      (checkCandidates (BitString.SubsetSum.hash v.1) v.2
        (candidateList (fun r => pred (response A w) v.1 v.2 c r ^^ flip) masks))) := by
  exact SubsetSumQueryLoop.law _ (fun x => decode c.2.1 (response A w c.2.2.2 x) ^^ flip)
    w hw (fun x => SubsetSumGuessMachine.law ..) masks _ _ v

abbrev Seed (n q k T : ℕ) := Bool × Coins n q (BitString T) × (Fin k → BitString n)
noncomputable def seeds (n q k t T : ℕ) [NeZero q] : PMF (Seed n q k T) :=
  (uniformOfFintype Bool).bind fun b => (draw n q t (uniformOfFintype (BitString T))).bind fun c =>
  (uniformOfFintype (Fin k → BitString n)).map (fun masks => (b,c,masks))

noncomputable def test (w : ℕ) (B : Machine) (a : Weights n q) (x : BitString n) :=
  let y := BitString.SubsetSum.hash a x
  (B.run (enc w (a,y))).map fun s => BitString.SubsetSum.hash a (SubsetSumDecoderExperiment.bits n s) == y
noncomputable def trial (w : ℕ) (A : Machine) (k t : ℕ) (a : Weights n q) :=
  (uniformOfFintype (BitString n)).bind fun x =>
    (seeds n q k t A.time).bind fun s => test w (machine w A k s.2.1 s.1 s.2.2) a x

theorem trial_eq (w : ℕ) (hw : 2*q≤2^w) (A : Machine) (k t : ℕ) (a : Weights n q) :
    trial w A k t a = experiment (draw n q t (uniformOfFintype (BitString A.time))) (response A w) k a := by
  unfold trial seeds test experiment inversionExperiment invertSigned invert invertFixed
  simp only [Cslib.Probability.PMF.monad_bind_eq_bind,PMF.bind_bind,PMF.bind_map,Function.comp_apply,law w hw,
    PMF.pure_map,bits_ofFn]
  rfl

theorem reduction (hq : SmallUnits n q) (w : ℕ) (hw : 2*q≤2^w) (A : Machine) (δ : ℝ) (hδ : 0<δ)
    (k t : ℕ) (hk : 0<k) (hs : (n:ℝ) ≤ 2*(δ/2)^2*(2^k-1 : ℕ)) :
    let real := (uniformOfFintype (BitString n)).bind (planted (q := q))
    let ideal := uniformOfFintype (Instance n q)
    (|A.acceptProb (real.map (enc w))-A.acceptProb (ideal.map (enc w))|/(2*(n+1))-δ)/8 - bias n q t ≤
      𝔼 a : Weights n q, (trial w A k t a true).toReal := by
  intro real ideal
  let D := response (n:=n) (q:=q) A w
  let ρ := uniformOfFintype (BitString A.time)
  have ee : gap ρ D=A.acceptProb (real.map (enc w))-A.acceptProb (ideal.map (enc w)) := by
    have h := SubsetSumSearch.mass A (enc w) real (observe ρ D) (observable A w)
    rw [show real=(uniformOfFintype (BitString n)).bind (planted (q := q)) from rfl,PMF.bind_bind,
      toReal_uniformOfFintype_bind_apply] at h
    unfold gap
    rw [h,SubsetSumSearch.mass A (enc w) ideal (observe ρ D) (observable A w)]
  simp_rw [trial_eq w hw]
  exact ee ▸ inversion_dyadic hq ρ D δ hδ k t hk hs


def costBound (w n k : ℕ) (A : Machine) :=
  let b := n*(nonzeroSelectors k).length
  let ds := List.replicate b (List.replicate (n+1) (0 : ZMod 1))
  let C := SubsetSumGuessMachine.budget A A.time
  SubsetSumQueryLoop.budget w n k C C ds

theorem cost (w : ℕ) (A : Machine) (k : ℕ) (c : Coins n q (BitString A.time))
    (flip : Bool) (masks : Fin k → BitString n) :
    (machine w A k c flip masks).cost ≤ costBound w n k A := by
  let M := SubsetSumGuessMachine.machine A (List.ofFn c.2.2.2) c.2.1 flip
  let C := SubsetSumGuessMachine.budget A A.time
  have hc : M.cost≤C := by simpa [M,C] using SubsetSumGuessMachine.cost A (List.ofFn c.2.2.2) c.2.1 flip
  have ht := (MLoop.time_le_cost M).trans hc
  apply (SubsetSumQueryLoop.cost M w masks (2*c.1.val+c.2.1.toNat) c.2.2.1).trans
  simp only [costBound,SubsetSumQueryLoop.budget,SubsetSumJobs.budget,SubsetSumJobs.sizeBound,
    SubsetSumJobs.work,SubsetSumQueryLoop.shifts,List.length_map,List.length_replicate,List.map_map,
    Function.comp_def,List.length_cons,List.length_ofFn,List.map_replicate,List.map_const',List.sum_replicate_nat]
  have hlen : (SubsetSumQueryLoop.queries masks).length=n*(nonzeroSelectors k).length := by
    simp [SubsetSumQueryLoop.queries,List.length_flatMap,Function.comp_def,Cslib.BitString.listSingles_eq_ofFn]
  simp only [hlen,SubsetSumQueryLoop.mapBound]
  gcongr

end Foundations.SubsetSumCompiled
