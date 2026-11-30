import Definitions.Def_Foundations_PRFOutputBlocksSingle
import Definitions.Def_Foundations_PRFOutputBlocksSchedule
import Definitions.Def_Foundations_InlineForward

/-! # The oracle machine for the full fixed-schedule PRF-to-PRG reduction
The fetch machine asks once for its input. The forwarding routine supplies
that input by making the prescribed PRF calls in order on the host channel.
The challenge encoder and the supplied decision machine then run unchanged. -/
namespace Foundations.PRFOutputBlocks.Reduction
open SigabaNeo Turing Cslib MRoutine Schedule

def limit (p : PRF.Params) (t : ℕ) := t*p.outLen + 2*p.inLen + 2*p.outLen + 2
noncomputable def routine (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) :=
  handler (limit p t) p.outLen (points e)
noncomputable def fetch (q : PRG.Params) (A : Machine) :=
  QFetchU.machine [] q.outLen ((Single.before q).andThenLin A)
noncomputable def red (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) (A : Machine) :=
  let h := routine p t e
  InlineFwd.fwdMachine (fun _ : Fin 1 => h) (fetch (params s p t) A) [] h.time (t*p.outLen)

noncomputable def factor (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) :=
  let h := routine p t e
  1 + (InlineFwd.fwdFactor0 (fun _ : Fin 1 => h) h.time (t*p.outLen) 0 * InlineFwd.wsFactor 0) *
    (QFetchU.factor 0 0 (t*p.outLen) * (500000*Single.beforeCost (params s p t)))

theorem red_cost (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) (A : Machine) :
    (red s p t e A).cost ≤ factor s p t e * A.cost := by
  let h := routine p t e
  let q := params s p t
  have hc : ((Single.before q).andThenLin A).cost ≤ 500000*Single.beforeCost q*A.cost :=
    (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Single.before_cost _)))
  have hf := (QFetchU.machine_cost [] q.outLen ((Single.before q).andThenLin A)).trans (Nat.mul_le_mul_left _ hc)
  have hr := (InlineFwd.cost_fwdMachine_le (fun _ : Fin 1 => h) (fetch q A) [] h.time (t*p.outLen)).trans
    (Nat.mul_le_mul_left _ hf)
  unfold red factor
  apply hr.trans
  change _ * (_ * (_ * A.cost)) ≤ (1 + _ * (_ * _))*A.cost
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.le_add_left .. 

def good (p : PRF.Params) (g : Word → PMF Word) := ∀ x, x.length = p.inLen →
  ∀ y ∈ (g x).support, y.length ≤ p.outLen

theorem collect_bound (p : PRF.Params) (g : Word → PMF Word) (hg : good p g)
    (xs : List Word) (hx : ∀ x ∈ xs, x.length = p.inLen) (z : Word) (hz : z ∈ (collect p g xs).support) :
    z.length ≤ xs.length * p.outLen := by
  induction xs generalizing z with
  | nil =>
    have : z = [] := by simpa [collect] using hz
    simp [this]
  | cons x xs ih =>
    have hl := hx x (.head ..)
    simp only [collect,PRF.evalOracle,hl,ite_true,PMF.map_comp,PMF.bind_map] at hz
    obtain ⟨a,ha,hb⟩ := (PMF.mem_support_bind_iff ..).mp hz
    obtain ⟨b,hb',rfl⟩ := (PMF.mem_support_map_iff ..).mp hb
    have := hg _ hl _ ha
    have := ih (fun v hv => hx v (.tail _ hv)) _ hb'
    simp only [Function.comp_apply,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem machine_run (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) (A : Machine)
    (g : Word → PMF Word) (hg : good p g) (input : Word := PRF.paramsWord p) :
    (red s p t e A).runWith (PRF.evalOracle p.inLen g) input () =
      ((collect p g (points e)).bind fun y => A.run (PRG.challengeWord (params s p t) y)).map (·,()) := by
  let G := collect p g (points e)
  let joint : Fin 1 × Word → StateT (Unit × Unit) PMF Word := fun _ st => G.map (·,st)
  let O := PRF.evalOracle p.inLen g
  have hx : ∀ x ∈ points e, x.length = p.inLen := by
    intro x h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact PRF.funWord_length _
  have hlen : ∀ z ∈ G.support, z.length ≤ t*p.outLen := fun z hz => by
    simpa [points] using collect_bound p g hg (points e) hx z hz
  let h := routine p t e
  have hhandler (q : Word) :
      Relay.FwdRuns O h (Inline.layout q [] []) fun u =>
        (joint (0,q) ((),u)).map fun r => (Inline.layout q r.1 [],r.2.2) := by
    have hqs (x : Word) (hx' : x ∈ points e) : (question x p.outLen).length ≤ limit p t := by
      simp [question,limit,SigabaNeo.Tape.Prog.length_frame,hx x hx'];omega
    have hh := runs (limit p t) p.outLen (points e) (by unfold limit;omega) hqs
    have hp := fwdRuns_of_sruns O h.machine h.time hh (state q [])
      ⟨q,[],rfl,by simp [points,limit];omega⟩
    rw [EtMR.layout_G]
    change Relay.FwdRuns O h (state q []) _
    have eta (v : H) : fwdF v.machine v.time = v := by cases v; unfold fwdF; congr <;> apply Subsingleton.elim
    rw [eta] at hp
    convert hp using 1
    funext u
    cases u
    rw [program_law _ _ hg _ hx]
    simp [joint,G,state,EtMR.layout_G,PMF.map_comp,Function.comp_def]
  have hJ (o : Fin 1) (q : Word) (st u : Unit) (r : Word × Unit × Unit)
      (hr : r ∈ (joint (o,q) (st,u)).support) : True ∧ r.1.length ≤ t*p.outLen := by
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact ⟨trivial,hlen z hz⟩
  rw [red,InlineFwd.runWith_fwdMachine _ _ _ _ _ O (fun _ : Unit => []) (fun _ => True)
    joint (fun _ => le_rfl) (fun _ q _ _ _ => hhandler q) (fun o q st u _ _ => hJ o q st u) () trivial rfl]
  rw [fetch,QFetchU.machine_law [] (params s p t).outLen joint ((Single.before (params s p t)).andThenLin A) ((),()) (fun r hr => (hJ (Fin.last 0) [] () () r hr).2)]
  simp only [joint,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  rw [LamportR.runWith_closed,Machine.run_andThenLin,Single.before_run _ _ (hlen _ hy),PMF.pure_bind,PMF.map_comp]
  rfl

theorem experiment (s : ℕ) (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) (A : Machine)
    (law : PMF (Word → PMF Word)) (hg : ∀ g ∈ law.support, good p g) :
    PRF.prfExp p law (red s p t e A) = (oracleView s p t e A law).map (·,()) := by
  simp only [PRF.prfExp,oracleView,queries_run,PMF.bind_map,PMF.map_bind,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro g h
  rw [machine_run _ _ _ _ _ _ (hg g h),PMF.map_bind]

theorem secure (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) (hf : PRF.WellFormed p I) (hs : PRF.Secure p I)
    (hbits : 2^s*factor s p t e ≤ 2^p.secBits) :
    PRG.Secure (params s p t) (Generator.impl s p I t e) := by
  intro A
  have h := hs (red s p t e A)
  obtain ⟨hr,hi⟩ := exact_views s p I t e A
  rw [← Generator.real_instance] at hr
  have real := experiment s p t e A (PRF.realFun p I) (by
    intro g hg x hx y hy
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact (hf k x (BitString.length_of_mem_support_uniformList hk) hx y hy).le)
  have ideal := experiment s p t e A (PRF.idealFun p) (by
    intro g hg x _ y hy
    obtain ⟨f,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    rw [(PMF.mem_support_pure_iff ..).mp hy];exact (PRF.funWord_length _).le)
  rw [real,ideal,hr,hi,PRPSwitch.outputsOne_map,PRPSwitch.outputsOne_map] at h
  change IndistBits s A.cost _ _
  unfold IndistBits Machine.acceptProb at *
  have hc : ((red s p t e A).cost : ℝ) ≤ (factor s p t e : ℝ)*A.cost := by exact_mod_cast red_cost s p t e A
  have hpos : (0:ℝ) < factor s p t e := by exact_mod_cast (show 0 < factor s p t e by exact Nat.add_pos_left Nat.zero_lt_one _)
  have hb : (2:ℝ)^s*(factor s p t e : ℝ) ≤ 2^p.secBits := by exact_mod_cast hbits
  apply le_of_mul_le_mul_left _ hpos
  rw [← mul_assoc,mul_comm (factor s p t e : ℝ)]
  exact (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans (h.trans hc)

end Foundations.PRFOutputBlocks.Reduction
