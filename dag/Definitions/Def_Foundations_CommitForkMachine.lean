import Definitions.Def_Foundations_CommitForkFormats

/-! The binding adversary in §3.12 runs the commitment stage once, copies its
private state, and evaluates both opening machines independently from that state. -/
namespace Foundations.CommitFork
open SigabaNeo SigabaNeo.Tape.Prog Cslib Cslib.Probability.PMF Turing

def width (F U V : Machine) := F.time+U.time+V.time
noncomputable def fork (F U V : Machine) :=
  let N := cap (width F U V)
  F.andThenLin ((duplicate N).andThenLin ((Carry.onFirst U N).andThenLin
    ((exchange N).andThenLin ((Carry.onFirst V N).andThenLin (finish N)))))

def forkBudget (F U V : Machine) :=
  let N := cap (width F U V)
  500000*F.cost*(500000*fmtBudget N*(500000*(Carry.onFirstFactor N*U.cost)*
    (500000*fmtBudget N*(500000*(Carry.onFirstFactor N*V.cost)*fmtBudget N))))

theorem chain (A B : Machine) {a b : ℕ} (ha : A.cost ≤ a) (hb : B.cost ≤ b) :
    (A.andThenLin B).cost ≤ 500000*a*b :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)

theorem fork_cost (F U V : Machine) : (fork F U V).cost ≤ forkBudget F U V :=
  chain _ _ le_rfl (chain _ _ (duplicate_cost _) (chain _ _ (Carry.cost_onFirst_le ..)
    (chain _ _ (exchange_cost _) (chain _ _ (Carry.cost_onFirst_le ..) (finish_cost _)))))

theorem onFirst3 (D : Machine) (B : ℕ) (s a b : List Bool)
    (hs : s.length ≤ B) (ha : a.length ≤ B) (hb : b.length ≤ B) :
    (Carry.onFirst D (cap B)).run (encodeTuple [s,a,b]) =
      (D.run s).map (fun w => encodeTuple [w,a,b]) := by
  exact Carry.run_onFirst D (cap B) s (encodeTuple [a,b])
    (by simp [encodeTuple_cons,encodeTuple_nil,length_frame,cap]; omega)

theorem fork_law (F U V : Machine) (x : List Bool) (μ : PMF (List Bool × List Bool))
    (hF : F.run x = μ.map (fun cs => encodeTuple [cs.1,cs.2])) :
    (fork F U V).run x = μ.bind (fun cs =>
      (U.run cs.2).bind fun u => (V.run cs.2).map fun v => encodeTuple [cs.1,[false],u,[true],v]) := by
  let B := width F U V
  rw [fork,Machine.run_andThenLin,hF,PMF.bind_map]
  apply bind_congr_on_support
  rintro ⟨c,s⟩ hcs
  have len := ElGamalR.length_le_time_of_mem_run F x (encodeTuple [c,s])
    (by rw [hF]; exact (PMF.mem_support_map_iff ..).2 ⟨(c,s),hcs,rfl⟩)
  simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at len
  have hc : c.length ≤ B := by dsimp [B,width]; omega
  have hs : s.length ≤ B := by dsimp [B,width]; omega
  dsimp only [Function.comp_apply]
  rw [Machine.run_andThenLin,duplicate_law B c s hc hs,PMF.pure_bind,Machine.run_andThenLin,
    onFirst3 U B s s c hs hs hc,PMF.bind_map]
  apply bind_congr_on_support
  intro u hu
  have hu' : u.length ≤ B := (ElGamalR.length_le_time_of_mem_run U s _ hu).trans (by dsimp [B,width];omega)
  dsimp only [Function.comp_apply]
  rw [Machine.run_andThenLin,exchange_law B u s c hu' hs hc,PMF.pure_bind,Machine.run_andThenLin,
    onFirst3 V B s u c hs hu' hc,PMF.bind_map]
  apply bind_congr_on_support
  intro v hv
  have hv' : v.length ≤ B := (ElGamalR.length_le_time_of_mem_run V s _ hv).trans (by dsimp [B,width];omega)
  exact finish_law _ _ _ _ hv' hu' hc
end Foundations.CommitFork
