import Definitions.Def_Foundations_WinternitzRoutineU
import Definitions.Def_Foundations_WinternitzUniform
import Definitions.Def_Foundations_WinternitzPostU
import Definitions.Def_Foundations_QFetchU

/-! # Uniform Winternitz inversion reduction using the supplied encoder -/
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

namespace Foundations.WinternitzUniformR
open SigabaNeo SigabaNeo.Inline Cslib Turing
open Foundations.Winternitz Foundations.WinternitzR
variable (p : Params) (k t : ℕ) (P : List Bool → List ℕ) (E : Machine)

noncomputable def inlineM (A : Machine 1) :=
  (QFetchU.kit.F 1 [] (advLenW p) A).inlineOracleInit (WinternitzRoutineU.H p E) [] (stLenW p)
    (WinternitzRoutineU.time p E+0*2) (ansBoundW p)

noncomputable def core (G : Machine) (A : Machine 1) :=
  (WinternitzPrepU.machine p k t G).andThenLin ((inlineM p E A).andThenLin (WinternitzPostU.machine p))

noncomputable def machine (G : Machine) (A : Machine 1) :=
  QFetchU.kit.F 0 [true] p.len (core p k t E G A)

variable (f : List Bool → List Bool)
theorem run_inlPost (hE : EncoderLaw p P E) (hd : 0<p.iters) (hR : IntoRange p.msgLen p.iters p.chains P) (hfl : LenPres p.len f)
    (A : Machine 1) (xs : List (List Bool)) (hxs : xs.length = p.chains)
    (hw : ∀ x ∈ xs, x.length = p.len) (y : List Bool) (hy : y.length = p.len) (j : ℕ)
    (hj : j ≤ p.chains * p.iters) :
    ((inlineM p E A).andThenLin (WinternitzPostU.machine p)).run (LamportR.encSt (stOf p f xs y j)) =
      (simRun p f P j xs y A).map fun r => post p j r.1 := by
  have hs := invW_stOf p f hfl xs hxs hw y hy j hj
  set a := advInput p (simPk p f j xs y) with ha
  set tbl := tableOf p f (baseW p xs y j) with htbl
  have hst : stOf p f xs y j = (a, j, tbl, false) := rfl
  rw [Machine.run_andThenLin, inlineM, Machine.run_inlineOracleInitP _ (WinternitzRoutineU.H p E) []
    (jointOW p P) LamportR.encSt (InvW p) (stLenW p) (WinternitzRoutineU.time p E) 0 (ansBoundW p)
    (WinternitzRoutineU.handles p E P hE hR _) (fun s hs => length_encSt_le p s hs) _ hs _ rfl]
  have hJ : jointOW p P (Fin.last 1, []) (stOf p f xs y j) = PMF.pure (a, stOf p f xs y j) := by
    rw [hst]
    simp [jointOW]
  rw [QFetchU.kit.law 1 [] (advLenW p) A LamportR.St (jointOW p P) [] _ (by
      rw [hJ]; intro r hr; rw [PMF.mem_support_pure_iff] at hr; subst hr
      exact hs.adv), hJ, PMF.pure_bind, hst, runWith_jointOW p P A a j tbl, PMF.map_comp,
    PMF.bind_map]
  have hO : oracleWith p (simAnsT p P j tbl) = oracleWith p (simAns p f P j xs y) :=
    oracleWith_congr p _ _ fun m hm => simAnsT_eq p P hR f xs hxs y j m hm
  rw [hO, ← PMF.bind_pure_comp]
  unfold simRun
  rw [← ha]
  congr 1
  funext r
  simp only [Function.comp_apply]
  rw [WinternitzPostU.machine_run p r.1 (rel a j tbl r.2) ⟨hs.adv, hs.pos, hs.keys, hs.words⟩ hd]
  rfl

variable (g : Impl IterOneWay.sig)

private theorem compose_run {J X : Type} (M N : Machine) (w : List Bool)
    (js : PMF J) (xs : PMF X) (enc : J → X → List Bool) (out : J → X → PMF (List Bool))
    (hM : M.run w = js.bind fun j => xs.map (enc j))
    (hN : ∀ j ∈ js.support, ∀ x ∈ xs.support, N.run (enc j x) = out j x) :
    (M.andThenLin N).run w = js.bind fun j => xs.bind (out j) := by
  rw [Machine.run_andThenLin,hM,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro j hj
  rw [PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ (hN j hj)

theorem core_run (hE : EncoderLaw p P E) (hR : IntoRange p.msgLen p.iters p.chains P)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0<p.len) (hd : 0<p.iters)
    (hq : 0<WinternitzPrepU.Q p) (A : Machine 1) (y : List Bool) (hy : y.length=p.len) :
    (core p k t E (g.machine IterOneWay.Alg.eval) A).run y =
      (NumberKit.expSampler (p.chains*p.iters) t).bind fun j =>
        (Lamport.uniformWords p.len p.chains).bind fun xs =>
          (simRun p f P j xs y A).map fun r => post p j r.1 := by
  apply compose_run (WinternitzPrepU.machine p k t (g.machine IterOneWay.Alg.eval))
    ((inlineM p E A).andThenLin (WinternitzPostU.machine p)) y
    (NumberKit.expSampler (WinternitzPrepU.Q p) t) (Lamport.uniformWords p.len p.chains)
    (fun j xs => LamportR.encSt (stOf p f xs y j)) (fun j xs => (simRun p f P j xs y A).map fun r => post p j r.1)
    (WinternitzPrepU.machine_run p k t g f hf hfl hn y hy hq)
  intro j hj xs hx
  obtain ⟨hl,hw⟩ := Lamport.mem_support_uniformWords hx
  exact run_inlPost p P E f hE hd hR hfl A xs hl hw y hy j (DHM.DHImpl.mem_support_expSampler hq hj).le

private theorem fetch_law (CC : Machine) (hd : 0<p.iters) (hf : Lamport.Computes (owParams k p) g f)
    (hfl : LenPres p.len f) (A : Machine 1)
    (hc : ∀ (y : List Bool), y.length=p.len → CC.run y =
      (NumberKit.expSampler (p.chains*p.iters) t).bind fun j =>
        (Lamport.uniformWords p.len p.chains).bind fun xs =>
          (simRun p f P j xs y A).map fun r => post p j r.1) :
    ReductionLaw1 p (owParams k p) g f P (NumberKit.expSampler (p.chains * p.iters) t) A
      (QFetchU.kit.F 0 [true] p.len CC) := by
  unfold ReductionLaw1
  have hO : IterOneWay.iowOracle (owParams k p) g (Fin.last 0, [true]) none =
      (uniformWord p.len).map (fun x => (f x, some (f x))) := by
    have hI : IterOneWay.IsIndex (owParams k p) [true] := by
      simp [IterOneWay.IsIndex, unary, owParams]; omega
    simp only [IterOneWay.iowOracle, if_pos hI]
    have e : (uniformWord (owParams k p).len).bind (fun x => IterOneWay.iter (owParams k p) g
        [true].length x) = (uniformWord p.len).bind (fun x => PMF.pure (f x)) := by
      apply Probability.PMF.bind_congr_on_support
      intro x hx
      have hxl := BitString.length_of_mem_support_uniformList hx
      rw [List.length_singleton, IterOneWay.iter_one]
      exact hf x hxl
    rw [e, show ((uniformWord p.len).bind fun x => PMF.pure (f x)) = (uniformWord p.len).map f from
      PMF.bind_pure_comp f _, PMF.map_comp]
    rfl
  have hB : ∀ r ∈ (IterOneWay.iowOracle (owParams k p) g (Fin.last 0, [true]) none).support,
      r.1.length ≤ p.len := by
    rw [hO]
    intro r hr
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact le_of_eq (hfl x (BitString.length_of_mem_support_uniformList hx))
  rw [QFetchU.kit.law 0 [true] p.len _ _ _ _ _ hB, hO, PMF.bind_map]
  have hC : ∀ x ∈ (uniformWord p.len).support,
      (Function.comp (fun r => CC.runWith
        (fun q => IterOneWay.iowOracle (owParams k p) g (q.1.castSucc, q.2)) r.1 r.2)
        (fun x => (f x, some (f x)))) x =
      (NumberKit.expSampler (p.chains * p.iters) t).bind fun j0 =>
        (Lamport.uniformWords p.len p.chains).bind fun xs =>
          (simRun p f P j0 xs (f x) A).map fun r =>
            (post p j0 r.1, some (f x)) := by
    intro x hx
    have hxl := BitString.length_of_mem_support_uniformList hx
    simp only [Function.comp_apply]
    rw [LamportR.runWith_closed, hc (f x) (hfl x hxl),
      PMF.map_bind]
    congr 1
    funext j
    rw [PMF.map_bind]
    congr 1
    funext xs
    rw [PMF.map_comp]
    rfl
  rw [Probability.PMF.bind_congr_on_support _ _ _ hC, PMF.bind_comm]
  congr 1
  funext j0
  unfold redJ1
  rw [PMF.bind_comm]

theorem law (hE : EncoderLaw p P E) (hq : 0<WinternitzPrepU.Q p) (hR : IntoRange p.msgLen p.iters p.chains P)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0 < p.len)
    (hd : 0 < p.iters) (A : Machine 1) :
    ReductionLaw1 p (owParams k p) g f P (NumberKit.expSampler (p.chains * p.iters) t) A
      (machine p k t E (g.machine IterOneWay.Alg.eval) A) := by
  exact fetch_law p k t P f g _ hd hf hfl A (core_run p k t P E f g hE hR hf hfl hn hd hq A)

def overhead (p : Params) (k t : ℕ) (E G : Machine) :=
  QFetchU.factor 0 1 p.len*(500000*(WinternitzPrepU.factor p k t*G.cost^36)*
    (500000*(WinternitzRoutineU.initCost p E*QFetchU.factor 1 0 (advLenW p))*WinternitzPostU.factor p))

theorem cost (G : Machine) (A : Machine 1) (hq : 0<WinternitzPrepU.Q p) :
    (machine p k t E G A).cost ≤ overhead p k t E G*A.cost := by
  have h := Machine.cost_inlineOracleInitP_le (QFetchU.kit.F 1 [] (advLenW p) A) (WinternitzRoutineU.H p E) []
    (stLenW p) (WinternitzRoutineU.time p E) 0 (ansBoundW p)
  have hi : (inlineM p E A).cost ≤ WinternitzRoutineU.initCost p E*(QFetchU.factor 1 0 (advLenW p)*A.cost) :=
    h.trans (Nat.mul_le_mul (WinternitzRoutineU.init_le p E) (QFetchU.kit.cost_le 1 [] (advLenW p) A))
  have h₁ := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 hi) (WinternitzPostU.machine_cost p))
  have h₂ := (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (WinternitzPrepU.cost p k t G hq)) h₁)
  apply (QFetchU.kit.cost_le 0 [true] p.len (core p k t E G A)).trans
  apply (Nat.mul_le_mul_left _ h₂).trans (le_of_eq ?_)
  simp only [List.length_singleton,overhead];ring

open HashSignU
private def Bounded (v : Params → ℕ → ℕ → Machine → Impl IterOneWay.sig → ℕ) : Prop :=
  ∃ K d : ℕ, ∀ p k t E g, v p k t E g ≤ K * uniformSize p k t E g ^ d

local macro "polynomial" : tactic => `(tactic| (
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add (by assumption) | exact pc _)))

private theorem dimensions (p : Params) (k t : ℕ) (E : Machine) (g : Impl IterOneWay.sig) :
    let Z := uniformSize p k t E g
    1≤Z ∧
    p.secBits≤1*Z^1 ∧
    p.len≤1*Z^1 ∧
    p.msgLen≤1*Z^1 ∧
    k≤1*Z^1 ∧
    p.chains≤1*Z^1 ∧
    p.iters≤1*Z^1 ∧
    E.cost≤1*Z^1 ∧
    (g.machine IterOneWay.Alg.eval).cost≤1*Z^1 ∧
    t≤1*Z^1 ∧
    p.iters-1≤1*Z^1 := by
  dsimp only
  simp only [one_mul,pow_one,uniformSize]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ IterOneWay.cost g ≤ _ ∧ _ ∧ _
  omega

private theorem st : Bounded (fun p _ _ _ _ => stLenW p) := by
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  change stLenW p ≤ _*Z^_
  unfold stLenW
  simp only [WinternitzPostU.adv_length]
  polynomial

private theorem capH : Bounded (fun p _ _ _ _ => WinternitzHandlerU.cap p) := by
  obtain ⟨Kst,dst,bst⟩ := st
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hst := bst p k t E g
  change WinternitzHandlerU.cap p ≤ _*Z^_
  unfold WinternitzHandlerU.cap wordsLen

  polynomial

private theorem route : Bounded (fun p _ _ _ _ => WinternitzRouteU.factor p) := by
  obtain ⟨Kst,dst,bst⟩ := st
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hst := bst p k t E g
  change WinternitzRouteU.factor p ≤ _*Z^_
  unfold WinternitzRouteU.factor WinternitzRouteU.B

  polynomial

private theorem answer : Bounded (fun p _ _ _ _ => WinternitzAnswerU.emitCost p (WinternitzHandlerU.cap p)) := by
  obtain ⟨KcapH,dcapH,bcapH⟩ := capH
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hcapH := bcapH p k t E g
  change WinternitzAnswerU.emitCost p (WinternitzHandlerU.cap p) ≤ _*Z^_
  unfold WinternitzAnswerU.emitCost WinternitzAnswerU.rowCost WinternitzRead.readCost

  polynomial

private theorem cnt : Bounded (fun p _ _ _ _ => WinternitzHandlerU.postCount p) := by
  obtain ⟨KcapH,dcapH,bcapH⟩ := capH
  obtain ⟨Kanswer,danswer,banswer⟩ := answer
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hcapH := bcapH p k t E g
  have hanswer := banswer p k t E g
  change WinternitzHandlerU.postCount p ≤ _*Z^_
  unfold WinternitzHandlerU.postCount

  polynomial

private theorem handler : Bounded (fun p _ _ _ _ => WinternitzHandlerU.factor p) := by
  obtain ⟨Kroute,droute,broute⟩ := route
  obtain ⟨Kst,dst,bst⟩ := st
  obtain ⟨KcapH,dcapH,bcapH⟩ := capH
  obtain ⟨Kcnt,dcnt,bcnt⟩ := cnt
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hroute := broute p k t E g
  have hst := bst p k t E g
  have hcapH := bcapH p k t E g
  have hcnt := bcnt p k t E g
  change WinternitzHandlerU.factor p ≤ _*Z^_
  unfold WinternitzHandlerU.factor WinternitzHandlerU.carryL WinternitzHandlerU.postCost

  polynomial

private theorem xx : Bounded (fun p _ _ E _ => WinternitzRoutineU.X p E) := by
  obtain ⟨Khandler,dhandler,bhandler⟩ := handler
  obtain ⟨Kst,dst,bst⟩ := st
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hhandler := bhandler p k t E g
  have hst := bst p k t E g
  change WinternitzRoutineU.X p E ≤ _*Z^_
  unfold WinternitzRoutineU.X

  polynomial

private theorem init : Bounded (fun p _ _ E _ => WinternitzRoutineU.initCost p E) := by
  obtain ⟨Kxx,dxx,bxx⟩ := xx
  obtain ⟨Kst,dst,bst⟩ := st
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hxx := bxx p k t E g
  have hst := bst p k t E g
  change WinternitzRoutineU.initCost p E ≤ _*Z^_
  unfold WinternitzRoutineU.initCost WinternitzRoutineU.desc WinternitzRoutineU.ZB WinternitzRoutineU.time ansBoundW
  simp only [WinternitzPostU.adv_length]
  polynomial

private theorem bb : Bounded (fun p _ _ _ _ => WinternitzPrepU.B p) := by
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  change WinternitzPrepU.B p ≤ _*Z^_
  unfold WinternitzPrepU.B WinternitzPrepU.Q WinternitzPrepU.T
  simp only [(WinternitzUniform.lengths p k).2]
  polynomial

private theorem sample : Bounded (fun p _ t _ _ => WinternitzPrepU.sampleCost p t) := by
  obtain ⟨Kbb,dbb,bbb⟩ := bb
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hbb := bbb p k t E g
  change WinternitzPrepU.sampleCost p t ≤ _*Z^_
  unfold WinternitzPrepU.sampleCost WinternitzPrepU.Q WinternitzPrepU.T WinternitzRead.readCost

  polynomial

private theorem finalC : Bounded (fun p _ _ _ _ => WinternitzPrepU.finalCost p) := by
  obtain ⟨Kbb,dbb,bbb⟩ := bb
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hbb := bbb p k t E g
  change WinternitzPrepU.finalCost p ≤ _*Z^_
  unfold WinternitzPrepU.finalCost WinternitzPrepU.emitCost WinternitzPrepU.Q WinternitzRead.readCost WinternitzPrepU.T
  simp only [(WinternitzUniform.lengths p k).2]
  polynomial

private theorem width : Bounded (fun p k _ _ _ => WinternitzBatch.width (owPw p k) p.len p.iters) := by
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  change WinternitzBatch.width (owPw p k) p.len p.iters ≤ _*Z^_
  unfold WinternitzBatch.width WinternitzChainU.cap
  simp only [(WinternitzUniform.lengths p k).1]
  polynomial

private theorem batchCap : Bounded (fun p k _ _ _ => WinternitzBatch.cap (WinternitzPrepU.Q p) (WinternitzBatch.width (owPw p k) p.len p.iters) (WinternitzPrepU.T p)) := by
  obtain ⟨Kwidth,dwidth,bwidth⟩ := width
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hwidth := bwidth p k t E g
  change WinternitzBatch.cap (WinternitzPrepU.Q p) (WinternitzBatch.width (owPw p k) p.len p.iters) (WinternitzPrepU.T p) ≤ _*Z^_
  unfold WinternitzBatch.cap WinternitzPrepU.Q WinternitzPrepU.T

  polynomial

private theorem job : Bounded (fun p k _ _ _ => WinternitzJobs.factor (owPw p k) p.len p.iters (WinternitzPrepU.Q p) (WinternitzPrepU.T p)) := by
  obtain ⟨KbatchCap,dbatchCap,bbatchCap⟩ := batchCap
  obtain ⟨Kwidth,dwidth,bwidth⟩ := width
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hbatchCap := bbatchCap p k t E g
  have hwidth := bwidth p k t E g
  have hT : WinternitzPrepU.T p ≤ _*Z^_ := pb_mul h5 (pb_add hZ h6 (pc 1))
  change WinternitzJobs.factor (owPw p k) p.len p.iters (WinternitzPrepU.Q p) (WinternitzPrepU.T p) ≤ _*Z^_
  unfold WinternitzJobs.factor WinternitzJobs.prepCost WinternitzJobs.unitCost WinternitzBatch.stepCost WinternitzChainU.stepCost WinternitzChainU.finCost LamportMap.finCost
  simp only [(WinternitzUniform.lengths p k).1]
  polynomial

private theorem prep : Bounded (fun p k t _ _ => WinternitzPrepU.factor p k t) := by
  obtain ⟨Ksample,dsample,bsample⟩ := sample
  obtain ⟨KfinalC,dfinalC,bfinalC⟩ := finalC
  obtain ⟨Kjob,djob,bjob⟩ := job
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hsample := bsample p k t E g
  have hfinalC := bfinalC p k t E g
  have hjob := bjob p k t E g
  change WinternitzPrepU.factor p k t ≤ _*Z^_
  unfold WinternitzPrepU.factor

  polynomial

private theorem post : Bounded (fun p _ _ _ _ => WinternitzPostU.factor p) := by
  obtain ⟨Kst,dst,bst⟩ := st
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hst := bst p k t E g
  change WinternitzPostU.factor p ≤ _*Z^_
  unfold WinternitzPostU.factor WinternitzPostU.checkCost WinternitzPostU.B WinternitzPostU.N canonLenW

  polynomial

theorem uniform : ∃ K d : ℕ, ∀ p k t E (g : Impl IterOneWay.sig),
    overhead p k t E (g.machine IterOneWay.Alg.eval) ≤ K * uniformSize p k t E g ^ d := by
  obtain ⟨Kinit,dinit,binit⟩ := init
  obtain ⟨Kprep,dprep,bprep⟩ := prep
  obtain ⟨Kpost,dpost,bpost⟩ := post
  apply Exists.intro;apply Exists.intro;intro p k t E g
  let Z := uniformSize p k t E g
  obtain ⟨hZ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := dimensions p k t E g
  have hinit := binit p k t E g
  have hprep := bprep p k t E g
  have hpost := bpost p k t E g
  change overhead p k t E (g.machine IterOneWay.Alg.eval) ≤ _*Z^_
  unfold overhead QFetchU.factor
  simp only [WinternitzPostU.adv_length]
  polynomial

end Foundations.WinternitzUniformR
