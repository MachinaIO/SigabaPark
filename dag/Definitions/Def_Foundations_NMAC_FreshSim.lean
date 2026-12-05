import Definitions.Def_Foundations_NMAC_FreshMachine
import Definitions.Def_Foundations_LamportPostU

/-! # A polynomial-cost simulation of the NMAC fresh-answer game

The simulation returns the encoded ordered query list needed by the pair
selector. The virtual input and the serialized initial oracle state can be
chosen independently. -/
namespace Foundations.NMAC.FreshTable
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM Foundations.HashSignU

def extractP (B : ℕ) : Prog 42 := rdL 2 5 B [3,41,4]
noncomputable def extract (K : ℕ) : Machine := parseM [1,2] (extractP (2*K+3)) (2*K+3) (2*K+2)

theorem run_extract (K N : ℕ) (o : List Bool) (st : VTab)
    (hl : o.length + (enc N st).length ≤ K) :
    (extract K).run (encodeTuple [o,enc N st]) = PMF.pure (PairMachine.table st) := by
  have h := hl
  rw [enc,PRFMAC.length_three] at h
  rw [extract,extractP,run_parseM _ (by unfold Reserved;decide) _ (lf_rdL ..) (cf_rdL ..) _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro a (rfl|rfl) <;> omega)
    (by rw [PRFMAC.length_two];omega),run_rdL (by decide) _ _ [cache st,PairMachine.table st,unary (N-st.length)]
    [] _ rfl (by decide) (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro w (rfl|rfl|rfl) <;> omega)
    (by simp [ld,updApp,enc]) (by rfl)]
  simp [ld,updApp]

theorem cost_extract (K : ℕ) : (extract K).cost ≤
    KM*((2*K+2)+2*(8*(2*K+3)+2)+(3*(8*(2*K+3)+2)+1)+2)^2 := by
  apply (cost_parseM_le _ (lf_rdL ..) _ _).trans
  simp [extractP,pcount_rdL]

noncomputable def IHBound (p : PrefixFreePRF.Params) (A : Machine 1) :=
  (GGMRoutine.KD+5703)*(A.time+bound p (A.time+1)+(handler p (A.time+1) A.time).cost+1)^6

noncomputable def simCost (p : PrefixFreePRF.Params) (pw : List Bool) (A : Machine 1) :=
  let N := A.time+1
  let E := bound p N
  let K := A.time+2+2*E
  let H := IHBound p A
  let cf := (10*H*((pw.length+2)*(pw.length+3))+(H+2*p.outLen+4+17)+4*E+21)*A.cost
  500000*(wordMP (enc N [])).cost*(500000*cf*(500000*(LamportPostU.unpack K).cost*(extract K).cost))

private theorem compiledHandles {σ : Type} (c : ℕ) (compile : GGM.RoutineSpec c 6)
    (A : Machine 1) (E L : ℕ) (M : Machine) (en : σ → List Bool) (good : σ → Prop)
    (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (hlen : ∀ st, good st → (en st).length ≤ E)
    (hlaw : ∀ (q : List Bool) st, q.length ≤ A.time+1 → good st → M.run (encodeTuple [q,en st]) =
      (O (0,q) st).map (fun y => encodeTuple [y.1,en y.2]))
    (hinv : ∀ q st, good st → ∀ y ∈ (O q st).support, good y.2 ∧ y.1.length ≤ L) :
    ∃ (m : ℕ) (R : Routine (m+3)),
      HandlesP A (fun _ : Fin 1 => R) O en good (c*(A.time+E+M.cost+1)^6) 0 L ∧
      linDescFactor (fun _ : Fin 1 => R) ≤ c*(A.time+E+M.cost+1)^6 := by
  obtain ⟨m,R,hr,hd⟩ := compile A.time E M en good (fun q => O (0,q)) hlen hlaw
  refine ⟨m,R,⟨?_,fun o q st _ h y hy => hinv (o,q) st h y hy⟩,hd⟩
  intro o q st hq hg
  have he := hr q st hg
  rw [List.take_of_length_le (hq.trans (Nat.le_succ _))] at he
  simpa only [Subsingleton.elim o 0,Nat.zero_mul,Nat.add_zero] using he

private theorem handles (p : PrefixFreePRF.Params) (A : Machine 1) :
    ∃ (m : ℕ) (R : Routine (m+3)),
      HandlesP A (fun _ : Fin 1 => R) (Cap.oracle p (A.time+1)) (enc (A.time+1))
        (Cap.Good p (A.time+1)) (IHBound p A) 0 p.outLen ∧
      linDescFactor (fun _ : Fin 1 => R) ≤ IHBound p A :=
  compiledHandles _ GGMRoutine.routine_of_machine_main A _ _ (handler p (A.time+1) A.time)
    _ _ _ (enc_length p _) (run_handler p _ _) (Cap.good_step p _)

private theorem triple_cost (M I P E : Machine) (c : ℕ) (hI : I.cost ≤ c) :
    (M.andThenLin (I.andThenLin (P.andThenLin E))).cost ≤
      500000*M.cost*(500000*c*(500000*P.cost*E.cost)) := by
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  apply Nat.mul_le_mul_left
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hI) (Machine.cost_andThenLin_le_mul _ _)

private theorem sizes {a b t e : ℕ} (ha : a ≤ t) (hb : b ≤ e) :
    a+2+2*b ≤ t+2+2*e ∧ a+b ≤ t+2+2*e := by omega

private theorem simulationAux (p : PrefixFreePRF.Params) (pw : List Bool) (A : Machine 1)
    (H : ℕ) {m : ℕ} (R : Routine (m+3))
    (hs : HandlesP A (fun _ : Fin 1 => R) (Cap.oracle p (A.time+1)) (enc (A.time+1))
      (Cap.Good p (A.time+1)) H 0 p.outLen)
    (hdesc : linDescFactor (fun _ : Fin 1 => R) ≤ H) :
    let N := A.time+1
    let E := bound p N
    let K := A.time+2+2*E
    let cf := (10*H*((pw.length+2)*(pw.length+3))+(H+2*p.outLen+4+17)+4*E+21)*A.cost
    ∃ M : Machine, (∀ x, M.run x = (A.runWith (Cap.fresh p) pw []).map (fun z => PairMachine.table z.2)) ∧
      M.cost ≤ 500000*(wordMP (enc N [])).cost*(500000*cf*(500000*(LamportPostU.unpack K).cost*(extract K).cost)) := by
  dsimp only
  let N := A.time+1
  let E := bound p N
  let K := A.time+2+2*E
  let I := A.inlineOracleInit (fun _ : Fin 1 => R) pw E (H+0*1) p.outLen
  let post := (LamportPostU.unpack K).andThenLin (extract K)
  refine ⟨(wordMP (enc N [])).andThenLin (I.andThenLin post),?_,?_⟩
  ·
     intro x
     have good0 : Cap.Good p N [] := ⟨Nat.zero_le _,by simp⟩
     rw [Machine.run_andThenLin,run_wordMP,PMF.pure_bind,Machine.run_andThenLin,
       Machine.run_inlineOracleInitP A _ pw (Cap.oracle p N) (enc N) (Cap.Good p N) E H 0 p.outLen hs
         (enc_length p N) [] good0 _ rfl,PMF.bind_map,← Cap.run_eq p N A pw (Nat.lt_succ_self _),← PMF.bind_pure_comp]
     apply Probability.PMF.bind_congr_on_support
     intro z hz
     have hg := (GGM.final_mono (Cap.oracle p N) (fun _ => 0) (Cap.Good p N)
       (fun q st h y hy => ⟨(Cap.good_step p N q st h y hy).1,by simp⟩) A pw [] good0 z hz).1
     have he := enc_length p N z.2 hg
     have ho := StreamCipher.length_output_le A (Cap.oracle p N) pw [] z hz
     simp only [Function.comp_apply]
     dsimp only [post]
     rw [Machine.run_andThenLin,LamportPostU.unpack_run K _ _ (by
       rw [LamportR.length_pairOut];exact (sizes ho he).1),
       PMF.pure_bind,run_extract _ N _ _ (sizes ho he).2]
  · have hi := A.cost_inlineOracleInitP_le (fun _ : Fin 1 => R) pw E H 0 p.outLen
    have hsize : Nat.size (pw.length+2) ≤ pw.length+2 := Nat.size_le.mpr Nat.lt_two_pow_self
    have hI : I.cost ≤ (10*H*((pw.length+2)*(pw.length+3))+(H+2*p.outLen+4+17)+4*E+21)*A.cost := by
      apply hi.trans
      change initFactor _ (H+0*1) _ _ _ * A.cost ≤ _
      unfold initFactor fixFactor
      have hh : linDescFactor (fun _ : Fin 1 => R) ≤ H := hdesc
      simp only [Nat.zero_mul,Nat.add_zero,Nat.mul_one]
      have hs1 : Nat.size (pw.length+2)+1 ≤ pw.length+3 := Nat.succ_le_succ hsize
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) (Nat.mul_le_mul_left _ hs1)) _) _) _)
    exact triple_cost _ _ _ _ _ hI

theorem simulation (p : PrefixFreePRF.Params) (pw : List Bool) (A : Machine 1) :
    ∃ M : Machine, (∀ x, M.run x = (A.runWith (Cap.fresh p) pw []).map (fun z => PairMachine.table z.2)) ∧
      M.cost ≤ simCost p pw A := by
  obtain ⟨m,R,hs,hd⟩ := handles p A
  exact simulationAux p pw A (IHBound p A) R hs hd

open Foundations.HashSignU in
set_option maxHeartbeats 4000000 in
theorem cost_uniform : ∃ c e : ℕ, ∀ (p : PrefixFreePRF.Params) (pw : List Bool) (A : Machine 1) (Z : ℕ),
    1 ≤ Z → pw.length ≤ Z → p.blockLen ≤ Z → p.maxBlocks ≤ Z → p.outLen ≤ Z → A.cost ≤ Z →
    simCost p pw A ≤ c*Z^e := by
  apply Exists.intro; apply Exists.intro
  intro p pw A Z hZ hw hn hm ho ha
  have hw' := hw.trans (pv (Z := Z))
  have hn' := hn.trans (pv (Z := Z))
  have hm' := hm.trans (pv (Z := Z))
  have ho' := ho.trans (pv (Z := Z))
  have ha' := ha.trans (pv (Z := Z))
  have ht := (show A.time ≤ A.cost from Nat.le_add_right _ _).trans ha'
  let N := A.time+1
  have hE := enc_length p N [] ⟨Nat.zero_le _,by simp⟩
  have hh := cost_handler p (A.time+1) A.time
  dsimp only at hh
  unfold simCost
  dsimp only
  repeat' first
    | with_reducible assumption
    | with_reducible apply (cost_wordMP _).trans
    | with_reducible apply hh.trans
    | with_reducible apply (LamportPostU.unpack_cost _).trans
    | with_reducible apply (cost_extract _).trans
    | with_reducible apply hE.trans
    | unfold IHBound
    | unfold room
    | unfold bound
    | unfold entryBound
    | unfold PairMachine.tableBound
    | unfold Separate.wordBound
    | with_reducible apply pb_pow
    | with_reducible apply pb_mul
    | with_reducible apply pb_add hZ
    | exact pc _

end Foundations.NMAC.FreshTable
