import Definitions.Def_Foundations_PRFOutputBlocksTape

/-! # A compiled generator from a PRF at a fixed list of distinct points -/
namespace Foundations.PRFOutputBlocks.Generator
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open RevocationTree
open RevocationTree.SenderPrep (arg)
open GlueP GGMHM

noncomputable def evaluator (I : Impl PRF.sig) := Call.single (I.machine PRF.Alg.eval)

theorem evaluator_run (p : PRF.Params) (I : Impl PRF.sig) (k x : Word) :
    (evaluator I).run (arg (PRF.paramsWord p) k x) = PRF.eval p I k x := by
  rw [evaluator,Call.single_run,PRF.eval,PRF.evalWith,Glue.out1_eq_map _ _ rfl]
  rfl

def bound (s : ℕ) (p : PRF.Params) (t : ℕ) :=
  4*((PRG.paramsWord (params s p t)).length+(PRF.paramsWord p).length+p.keyLen+p.inLen+2)

noncomputable def capacity (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ) :=
  bound s p t + (evaluator I).time

noncomputable def genMachine (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) : Machine :=
  let F := capacity s p I t
  (Tape.prep (PRF.paramsWord p) (bound s p t) (points e)).andThenLin
    (Batch.machine (evaluator I) (Tape.finish F t) F t 0)

private theorem det_pM (P : Prog 42) (h : P.CoinFree) (n : ℕ) : (pM P n).Deterministic :=
  Kit.deterministic_machineC (.prog P) h _ _ _

noncomputable def impl (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) : Impl PRG.sig where
  machine _ := genMachine s p I t e
  deterministic := by
    intro _ _
    apply Carry.deterministic_andThenLin
    · apply det_pM
      exact show (rdL 0 39 _ [9,10]).coinFreeB && (Tape.packs _ _ _).coinFreeB = true from
        Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(Tape.pack_flags ..).2⟩
    · apply MLoop.deterministic_loopMachine
      · apply Carry.deterministic_andThenLin
        · exact I.deterministic _ rfl
        · exact det_pM _ (ElGamalM.cf_dec1P ..) _
      · exact det_pM _ (Batch.flags _).2 _
      · exact det_pM _ (Tape.finish_flags ..).2 _

theorem calls_support (M : Machine) (xs ys : List Word) (hy : ys ∈ (Batch.allCalls M xs).support) :
    ys.length = xs.length ∧ ∀ y ∈ ys, y.length ≤ M.time := by
  induction xs generalizing ys with
  | nil =>
    have : ys = [] := by simpa [Batch.allCalls] using hy
    simp [this]
  | cons x xs ih =>
    obtain ⟨y,hyr,hh⟩ := (PMF.mem_support_bind_iff ..).mp hy
    obtain ⟨zs,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
    obtain ⟨hl,hw⟩ := ih zs hz
    simpa [hl] using And.intro (ElGamalM.length_le_time_of_mem M x y hyr) hw

theorem eval_collect (p : PRF.Params) (I : Impl PRF.sig) (k : Word) (xs : List Word)
    (hx : ∀ x ∈ xs, x.length = p.inLen) :
    (Batch.allCalls (evaluator I) (xs.map (arg (PRF.paramsWord p) k))).map List.flatten =
      collect p (PRF.eval p I k) xs := by
  induction xs with
  | nil => simp [Batch.allCalls,collect,PMF.pure_map]
  | cons x xs ih =>
    simp only [collect,PRF.evalOracle,hx x (.head ..),if_true,List.map_cons,Batch.allCalls,
      evaluator_run,PMF.map_comp,PMF.map_bind,Function.comp_def,PMF.bind_map]
    congr 1
    funext w
    rw [← ih (fun z hz => hx z (.tail _ hz)),PMF.map_comp]
    rfl

theorem run_generator (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) (k : Word) (hk : k.length = p.keyLen) :
    PRG.gen (params s p t) (impl s p I t e) k = collect p (PRF.eval p I k) (points e) := by
  let N := bound s p t
  let F := capacity s p I t
  let xs := (points e).map (arg (PRF.paramsWord p) k)
  have hlen : xs.length = t := by simp [xs,points]
  have hx : ∀ x ∈ points e, x.length = p.inLen := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact PRF.funWord_length _
  have harg : ∀ x ∈ points e, (arg (PRF.paramsWord p) k x).length ≤ N := by
    intro x h
    simp [N,bound,arg,encodeTuple_cons,encodeTuple_nil,length_frame,hk,hx x h] <;> omega
  have hin : (encodeTuple [PRG.paramsWord (params s p t),k]).length ≤ N := by
    simp [N,bound,encodeTuple_cons,encodeTuple_nil,length_frame,hk] <;> omega
  have hF : (evaluator I).time ≤ F := Nat.le_add_left .. 
  have hs : ∀ y ∈ xs++[], y.length ≤ F := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (by simpa [xs] using hy : y ∈ (points e).map _)
    exact (harg x hx).trans (Nat.le_add_right ..)
  have h := Batch.run_machine (evaluator I) (Tape.finish F t) F xs [] hF hs
  simp only [List.length_nil,List.append_nil,List.nil_append,hlen] at h
  rw [PRG.gen,Glue.out1_eq_map _ _ rfl]
  change ((genMachine s p I t e).run _).map _ = _
  rw [genMachine,Machine.run_andThenLin,Tape.run_prep _ _ _ _ _ hin harg,PMF.pure_bind]
  change ((Batch.machine _ _ F t 0).run (encodeTuple xs)).map _ = _
  rw [h,PMF.map_bind,← eval_collect p I k _ hx,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro ys hy
  obtain ⟨hl,hw⟩ := calls_support _ xs ys hy
  rw [hlen] at hl
  rw [← hl,Tape.finish_run _ _ (fun y hy => (hw y hy).trans hF),PMF.pure_map]
  congr 1
  exact PRFMAC.dec1_encodeTuple_single _

theorem wellFormed (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) (hf : PRF.WellFormed p I) :
    PRG.WellFormed (params s p t) (impl s p I t e) := by
  intro k hk r hr
  rw [run_generator _ _ _ _ _ _ hk] at hr
  have step (xs : List Word) (hv : ∀ x ∈ xs, x.length = p.inLen)
      (z : Word) (hz : z ∈ (collect p (PRF.eval p I k) xs).support) :
      z.length = xs.length*p.outLen := by
    induction xs generalizing z with
    | nil =>
      have : z = [] := by simpa [collect] using hz
      simp [this]
    | cons x xs ih =>
      have hxl := hv x (.head ..)
      simp only [collect,PRF.evalOracle,hxl,ite_true,PMF.map_comp,PMF.bind_map] at hz
      obtain ⟨a,ha,hh⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp hh
      simpa [Function.comp_def,hf k x hk hxl a ha,ih (fun v h => hv v (.tail _ h)) b hb,Nat.succ_mul,Nat.add_comm]
  have hh := step (points e) (by
    intro x h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact PRF.funWord_length _) r hr
  simpa [points,params] using hh

theorem real_instance (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) :
    PRG.realInstance (params s p t) (impl s p I t e) = generated s p I t e := by
  unfold PRG.realInstance generated
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  rw [run_generator _ _ _ _ _ _ (BitString.length_of_mem_support_uniformList hk)]

noncomputable def costBound (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ) :=
  let N := bound s p t
  let F := capacity s p I t
  let C := Batch.capacity F (t+0)
  500000*(KM*(20*N+t*(22*N+p.inLen+(PRF.paramsWord p).length+16)+10)^2)*
    (MLoop.loopC (Batch.rotate C) (Tape.finish F t) C t *
      (Call.singleCost (I.machine PRF.Alg.eval).cost)^6)

theorem machine_cost (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (t : ℕ)
    (e : Fin t ↪ (Fin p.inLen → Bool)) :
    (genMachine s p I t e).cost ≤ costBound s p I t := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul_left
    have h := Tape.prep_cost (PRF.paramsWord p) (bound s p t) p.inLen (points e) (by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact (PRF.funWord_length _).le)
    simpa [points] using h
  · exact (Batch.machine_cost ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Call.single_cost _) _))

end Foundations.PRFOutputBlocks.Generator
