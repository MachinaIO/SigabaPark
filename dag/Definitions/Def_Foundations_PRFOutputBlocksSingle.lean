import Definitions.Def_Foundations_PRFOutputBlocksGenerator
import Definitions.Def_Foundations_RevocationTreeReceiver
import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_Impl_PRPSwitch

/-! # One-block instance of Boneh–Shoup Theorem 4.8
The oracle machine queries its single public point, frames the answer as the
generator challenge, and runs the supplied closed decision machine. -/
namespace Foundations.PRFOutputBlocks.Single
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib RevocationTree GGMHM GlueP

def headFrame (q : PRG.Params) := MultiTapeTM.frame (PRG.paramsWord q)

noncomputable def before (q : PRG.Params) : Machine :=
  (Device.frameM q.outLen).andThenLin (Call.addM (headFrame q) (2*q.outLen+1))

theorem before_run (q : PRG.Params) (y : Word) (hy : y.length ≤ q.outLen) :
    (before q).run y = PMF.pure (PRG.challengeWord q y) := by
  rw [before,Machine.run_andThenLin,Device.frame_run _ _ hy,PMF.pure_bind,Call.add_run]
  · rfl
  · simp [encodeTuple_single,length_frame]; omega

def beforeCost (q : PRG.Params) : ℕ := 500000*Device.frameCost q.outLen*
  Call.addCost (headFrame q).length (2*q.outLen+1)

theorem before_cost (q : PRG.Params) : (before q).cost ≤ beforeCost q :=
  (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Device.frame_cost _)) (Call.add_cost ..))

noncomputable def red (s : ℕ) (p : PRF.Params) (e : Fin 1 ↪ (Fin p.inLen → Bool)) (A : Machine) :=
  QFetchU.machine (PRF.funWord (e 0)) p.outLen ((before (params s p 1)).andThenLin A)

def factor (s : ℕ) (p : PRF.Params) : ℕ :=
  QFetchU.factor 0 p.inLen p.outLen * (500000*beforeCost (params s p 1))

theorem red_cost (s : ℕ) (p : PRF.Params) (e : Fin 1 ↪ (Fin p.inLen → Bool)) (A : Machine) :
    (red s p e A).cost ≤ factor s p * A.cost := by
  have h := QFetchU.machine_cost (PRF.funWord (e 0)) p.outLen ((before (params s p 1)).andThenLin A)
  rw [PRF.funWord_length] at h
  rw [factor,Nat.mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ ((Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (before_cost _)))))

theorem exact_law (s : ℕ) (p : PRF.Params) (e : Fin 1 ↪ (Fin p.inLen → Bool)) (A : Machine)
    (law : PMF (Word → PMF Word)) (hb : ∀ g ∈ law.support, ∀ y ∈ (g (PRF.funWord (e 0))).support,
      y.length ≤ p.outLen) :
    PRF.prfExp p law (red s p e A) = (oracleView s p 1 e A law).map (·,()) := by
  rw [PRF.prfExp,oracleView,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro g hg
  have ho : PRF.evalOracle p.inLen g (Fin.last 0, PRF.funWord (e 0)) () =
      (g (PRF.funWord (e 0))).map (·,()) := by simp [PRF.evalOracle,PRF.funWord_length]
  rw [red,QFetchU.machine_law _ _ _ _ _ (by
    rw [ho];intro r hr
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact hb g hg y hy),ho,PMF.bind_map]
  have hpts : points e = [PRF.funWord (e 0)] := by simp [points,List.ofFn_succ]
  rw [queries_run,hpts]
  simp only [collect,PRF.evalOracle,PRF.funWord_length,ite_true,PMF.pure_map,PMF.map_comp,
    PMF.bind_map,PMF.map_bind,PMF.bind_bind,PMF.pure_bind,List.append_nil,Function.comp_apply]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  dsimp only [Function.comp_apply]
  rw [LamportR.runWith_closed,Machine.run_andThenLin,before_run _ _ (by simpa [params] using hb g hg y hy),
    PMF.pure_bind]

theorem secure (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (e : Fin 1 ↪ (Fin p.inLen → Bool))
    (hf : PRF.WellFormed p I) (hs : PRF.Secure p I) (hbits : 2^s*factor s p ≤ 2^p.secBits) :
    PRG.Secure (params s p 1) (Generator.impl s p I 1 e) := by
  intro A
  have h := hs (red s p e A)
  obtain ⟨hr,hi⟩ := exact_views s p I 1 e A
  rw [← Generator.real_instance] at hr
  have real := exact_law s p e A (PRF.realFun p I) (by
    intro g hg y hy
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact (hf k _ (BitString.length_of_mem_support_uniformList hk) (PRF.funWord_length _) y hy).le)
  have ideal := exact_law s p e A (PRF.idealFun p) (by
    intro g hg y hy
    obtain ⟨f,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    have he := (PMF.mem_support_pure_iff ..).mp hy
    rw [he];exact (PRF.funWord_length _).le)
  rw [real,ideal,hr,hi,PRPSwitch.outputsOne_map,PRPSwitch.outputsOne_map] at h
  change IndistBits s A.cost _ _
  unfold IndistBits Machine.acceptProb at *
  have hc : ((red s p e A).cost : ℝ) ≤ (factor s p : ℝ)*A.cost := by exact_mod_cast red_cost s p e A
  have hfpos : (0:ℝ) < factor s p := by
    exact_mod_cast (show 0 < factor s p by unfold factor QFetchU.factor beforeCost Device.frameCost Call.addCost KM; positivity)
  have hb : (2:ℝ)^s*(factor s p : ℝ) ≤ 2^p.secBits := by exact_mod_cast hbits
  apply le_of_mul_le_mul_left _ hfpos
  rw [← mul_assoc,mul_comm (factor s p : ℝ)]
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (h.trans hc)

end Foundations.PRFOutputBlocks.Single
