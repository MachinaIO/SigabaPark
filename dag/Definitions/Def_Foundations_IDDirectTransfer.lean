import Definitions.Def_Foundations_SigmaMachineRewind
import Definitions.Def_Foundations_IDDirectFork

/-! # From the oracle game to the compiled two-pass machine
Transfer both successful passes through the conditional coupling. A finisher
receives only the two recorded response packets. Its law can use the fact that
their commitment was shared, without requiring that commitment on tape. -/
namespace Foundations.IDDirectBridge
open SigabaNeo Cslib Turing MultiTapeMachine SchnorrID RewindKit CoinLog StopSim
open scoped ENNReal
abbrev Pass := W × W
open Classical in
theorem pair {X Y : Type} (μ : PMF X) (fx : X → Option Pass) (ν : PMF Y) (gy : Y → Option Pass)
    (good : Pass → Prop) (G : Y → Y → PMF Bool)
    (valid : ∀ v,(μ.map fx) (some v)≠0 → good v)
    (dom : ∀ v,(μ.map fx) (some v)≤(ν.map gy) (some v))
    (out : ∀ y y' v v',gy y=some v → gy y'=some v' → good v → good v' → v.1≠v'.1 → G y y' true=1) :
    (μ.bind fun x => μ.map (fun x' => distinct (fx x) (fx x'))) true ≤
      (ν.bind fun y => ν.bind fun y' => G y y') true := by
  let a := μ.map fx
  let b := ν.map gy
  let H (u u' : Option Pass) := ∃ v v',u=some v ∧ u'=some v' ∧ good v ∧ good v' ∧ v.1≠v'.1
  have L : (μ.bind fun x => μ.map (fun x' => distinct (fx x) (fx x')))=a.bind (fun v => a.map (distinct v)) := by
    simp only [a,PMF.bind_map,PMF.map_comp,Function.comp_def]
  have R : ∑' u,b u*∑' u',b u'*(if H u u' then 1 else 0)≤(ν.bind fun y => ν.bind fun y' => G y y') true := by
    rw [show b=ν.map gy from rfl,SchnorrID.tsum_map_mul ν gy,PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
    rw [SchnorrID.tsum_map_mul ν gy,PMF.bind_apply]
    apply ENNReal.tsum_le_tsum;intro z;apply mul_le_mul' le_rfl
    split_ifs with h
    · obtain ⟨v,w,hv,hw,gv,gw,ne⟩ := h
      rw [out y z v w hv hw gv gw ne]
    · exact zero_le
  apply le_trans _ R
  rw [L,PMF.bind_apply]
  simp_rw [map_apply_tsum a (fun v' => distinct _ v') true]
  apply ENNReal.tsum_le_tsum;intro u;cases u with
  | none => simp [distinct]
  | some v =>
    by_cases av : a (some v)=0
    · simp [av]
    apply mul_le_mul' (dom v)
    apply ENNReal.tsum_le_tsum;intro u;cases u with
    | none => simp [distinct]
    | some z =>
      by_cases az : a (some z)=0
      · simp [az]
      apply mul_le_mul' (dom z)
      by_cases ne : v.1=z.1
      · simp [distinct,ne]
      · have hh : H (some v) (some z) := ⟨v,z,rfl,rfl,valid v av,valid z az,ne⟩
        simp [distinct,ne,hh]

noncomputable def feed (p : ID.Params) (ℓ : ℕ) (A : Machine 3) (vk : W) (F : W → PMF Bool) :=
  (Pipe.pipeM (IDClosedRewind.source p ℓ A) (IDClosedRewind.mark p ℓ A)
      (IDClosedRewind.clock p ℓ vk.length A)).run vk |>.bind F

theorem transfer (p : ID.Params) (I : Impl ID.sig) (vk sk : W) (ℓ : ℕ) (keep : W → W)
    (good : W → W → W → Prop) (hl : Laws p I ℓ vk keep good) (A : Machine 3)
    (F : W → PMF Bool) (out : ∀ u c z d t, good u c z → good u d t → c≠d →
      F (encodeTuple [encodeTuple [c,z],encodeTuple [d,t]]) true=1) :
    twice p I vk sk A true≤feed p ℓ A vk F true := by
  obtain ⟨J,left,right,dom⟩ := physical keep good sk hl A
  let N := IDClosedRewind.source p ℓ A
  let tag := IDClosedRewind.mark p ℓ A
  let T := IDClosedRewind.clock p ℓ vk.length A
  have lhs : heads p I vk sk A=J.map Prod.fst := left.symm
  have rhs : stopRun N tag T (N.initialConfig vk)=J.map Prod.snd := right.symm
  rw [twice,lhs,PMF.bind_map,feed,Pipe.run_pipeM_twoPassC,twoPassC_eq_stopRun,rhs,PMF.bind_map,PMF.bind_bind,PMF.bind_map]
  apply SigmaMachineRewind.mono_bind
  intro s hs
  let D := Split.resume (recorded p I vk sk) s.1
  let E := contLaw N s.2.2 s.2.1
  have step := pair D wd E (fun y => read y.tapes.output) (fun v => good (commitment s.1) v.1 v.2)
    (fun y z => F (encodeTuple [y.tapes.output,z.tapes.output])) (by
      intro v hv
      rw [← PMF.mem_support_iff,PMF.mem_support_map_iff] at hv
      obtain ⟨x,hx,hv⟩ := hv
      have hs1 : s.1∈(J.map Prod.fst).support := (PMF.mem_support_map_iff ..).mpr ⟨s,hs,rfl⟩
      rw [left] at hs1
      exact good_resume keep good sk hl A s.1 hs1 x hx v hv) (dom s hs) (by
      rintro y y' ⟨c,z⟩ ⟨d,t⟩ a b h h' diff
      rw [exact_pass a,exact_pass b]
      exact out _ _ _ _ _ h h' diff)
  simpa only [D,E,N,pairLaw,PMF.bind_bind,PMF.bind_map,Function.comp_def] using step
end Foundations.IDDirectBridge
