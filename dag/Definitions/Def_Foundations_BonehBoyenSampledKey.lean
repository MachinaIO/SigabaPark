import Definitions.Def_Foundations_BonehBoyenPuncturedKeyGen
import Definitions.Def_Foundations_BonehBoyenRandomSigner
import Definitions.Def_Foundations_BLSSamplerLaw

/-! A bounded off-target key extraction sampler on public challenge points.
The tape draws its own fresh mask, pads its residue encoding, evaluates the
field expressions and emits the two private-key points. -/
namespace Foundations.BonehBoyen.SampledKey
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib ShamirRoot RSAHashStages RSAHashWires PuncturedPoints
open scoped ENNReal
def width (P : CP) := P.val.q.log2+1
def sizes (P : CP) := CurveField.sizes P.val.q 4 ++ [CurvePoint.size P.val.curve,CurvePoint.size P.val.curve]
def input (P : CP) (i j κ δ : F P) (A B : Word) :=
  CurveField.fields P.val.q [i.val,j.val,κ.val,δ.val]++[A,B]
def output (P : CP) (i j κ δ t : F P) (A B : Pairing.BasePoint) :=
  let ks := PuncturedPoints.key P A B i j κ δ t
  encodeTuple [encodeTuple [P.val.curve.encPoint ks.1,P.val.curve.encPoint ks.2]]

noncomputable def random (P : CP) (t : ℕ) : Stage :=
  let M := BLSBoundedSampler.machine (width P) t
  ⟨M,M.cost,le_rfl⟩
def insert (P : CP) := tuple [.reg 1,.reg 2,.reg 3,.reg 4,
  RandomSigner.padded (width P) (CurveField.W P.val.q) (.payload (width P) (.reg 0)),.reg 5,.reg 6]
noncomputable def stage (P : CP) (t : ℕ) :=
  ShamirRoot.seq (save (sizes P) (.literal (BLSBoundedSampler.input (width P) P.val.q)) (random P t))
    (ShamirRoot.seq (route ((2*width P+1)::sizes P) (insert P)) (PuncturedKeyGen.stage P))

private theorem pipeline {α : Type} (f g : Stage) (x : Word) (D : PMF α) (pre post : α → Word)
    (hf : f.M.run x=D.map pre) (hg : ∀ v, g.M.run (pre v)=PMF.pure (post v)) :
    (ShamirRoot.seq f g).M.run x=D.map post := by
  rw [ShamirRoot.seq,Machine.run_andThenLin,hf,PMF.bind_map,PMF.map]
  exact RSATDF.MachAssembly.bind_congr_support _ _ _ (fun v _ => hg v)

attribute [local irreducible] PuncturedKeyGen.stage BLSBoundedSampler.machine
set_option maxHeartbeats 800000 in
theorem run (P : CP) (hq : 3<P.val.q) (t : ℕ) (a b i j κ δ : F P) :
    (stage P t).M.run (encodeTuple (input P i j κ δ (P.val.g1 a.val) (P.val.g1 b.val))) =
      (BLSBoundedSampler.boundedFin P.val.q t).map fun v =>
        output P i j κ δ (v.val : F P) (pt P a) (pt P b) := by
  let xs := input P i j κ δ (P.val.g1 a.val) (P.val.g1 b.val)
  have len (u : F P) : (P.val.g1 u.val).length=CurvePoint.size P.val.curve := CurvePoint.point_len ..
  have lens : xs.map List.length=sizes P := by simp [xs,input,sizes,CurveField.lens,len]
  have ran := GQTape.save_law (sizes P) (.literal (BLSBoundedSampler.input (width P) P.val.q)) (random P t) xs lens
  have rand : (random P t).M.run (BLSBoundedSampler.input (width P) P.val.q) =
      (BLSBoundedSampler.boundedFin P.val.q t).map (fun v => BLSBoundedSampler.word (width P) v.val) :=
    BLSBoundedSampler.machine_fin P.val.q t
  simp only [eval,List.map_id,rand,PMF.map_comp] at ran
  change (stage P t).M.run (encodeTuple xs)=_
  unfold stage
  apply pipeline _ _ _ _ _ _ ran
  intro v
  let z := BLSBoundedSampler.word (width P) v.val
  have lz : z.length=2*width P+1 := by simp [z,BLSBoundedSampler.word,encodeTuple_cons,encodeTuple_nil]
  have ly : (z::xs).map List.length=(2*width P+1)::sizes P := by simp [lz,lens]
  have get : payload false (width P) z=toBits (width P) v.val := by
    simpa [z,BLSBoundedSampler.word,encodeTuple_cons,encodeTuple_nil] using payload_frame (toBits (width P) v.val) []
  have pad := RandomSigner.pad (width P) (CurveField.W P.val.q) v.val (by
    have h := Nat.lt_size.mpr (Nat.log2_self_le (by omega : P.val.q≠0))
    change P.val.q.log2+1≤P.val.q.size+1;omega) (v.isLt.trans Nat.lt_log2_self)
  have elem : (v.val:F P).val=v.val := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt v.isLt]
  have e : eval id (encodeTuple (z::xs)) (z::xs) (insert P) =
      encodeTuple (PuncturedKeyGen.raw P i j κ δ (v.val:F P)++[P.val.g1 a.val,P.val.g1 b.val]) := by
    simp [insert,eval_tuple,eval,RandomSigner.padded,xs,input,PuncturedKeyGen.raw,CurveField.fields,get,elem,pad,AdditivePad.word]
  exact (followed (route ((2*width P+1)::sizes P) (insert P)) (PuncturedKeyGen.stage P) _ _ ((route_run _ (insert P) (z::xs) ly).trans (congrArg PMF.pure e))).trans
    (PuncturedKeyGen.run P hq a b i j κ δ (v.val:F P)).2

theorem event (P : CP) (hq : 3<P.val.q) (t : ℕ) (a b i j κ δ : F P) (E : Word → Prop) :
    (1-(1/2:ℝ)^t)*prob ((BLSGroupROM.uniformScalar P).map fun v =>
      output P i j κ δ (v.val:F P) (pt P a) (pt P b)) E ≤
      prob ((stage P t).M.run (encodeTuple (input P i j κ δ (P.val.g1 a.val) (P.val.g1 b.val)))) E := by
  classical
  rw [run P hq];unfold prob;rw [PMF.toOuterMeasure_map_apply,PMF.toOuterMeasure_map_apply]
  let good : Set (Fin P.val.q) := {v | E (output P i j κ δ (v.val:F P) (pt P a) (pt P b))}
  have mass (v : Fin P.val.q) : ENNReal.ofReal (1-(1/2:ℝ)^t)*BLSGroupROM.uniformScalar P v ≤
      BLSBoundedSampler.boundedFin P.val.q t v := by
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)) (PMF.apply_ne_top _ _)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by have := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=t);linarith)]
    exact BLSBoundedSampler.fin_mass P.val.q t v
  have obs : ENNReal.ofReal (1-(1/2:ℝ)^t)*(BLSGroupROM.uniformScalar P).toOuterMeasure good≤
      (BLSBoundedSampler.boundedFin P.val.q t).toOuterMeasure good := by
    rw [PMF.toOuterMeasure_apply,PMF.toOuterMeasure_apply,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum;intro v
    by_cases hv : v∈good
    · simpa only [Set.indicator_of_mem hv] using mass v
    · simp only [Set.indicator_of_notMem hv,mul_zero,le_refl]
  have real := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Probability.PMF.toOuterMeasure_le_one _ _)) obs
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by have := pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)≤1) (n:=t);linarith)] at real
  exact real
end Foundations.BonehBoyen.SampledKey
