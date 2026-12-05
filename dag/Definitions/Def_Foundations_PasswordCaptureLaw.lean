import Definitions.Def_Foundations_PasswordProtocol
import Definitions.Def_Foundations_NumberKit
import Definitions.Def_Foundations_PasswordCapture
import Definitions.Def_Foundations_PasswordChannels
namespace Foundations.PasswordCapture
open SigabaNeo Cslib Turing MultiTapeMachine StopSim SchnorrID
variable {A : Machine 3} {x : List Bool}
abbrev Source (A : Machine 3) (x : List Bool) := Config A.tapes Bool (Fin A.states) (Fin 3) x
def phase (b : Bool) : Fin 7 := if b then 1 else 0
def buf (c : Source A x) := (c.channels 1).queryBuffer
def mem (c : Source A x) : Fin (A.tapes+1) → ℤ → Option Bool := Fin.lastCases (tapeOfList (buf c)) c.tapes.workTapes
def ptr (c : Source A x) : Fin (A.tapes+1) → ℤ := Fin.lastCases ((buf c).length : ℤ) c.tapes.workTapePos
def embed (c : Source A x) (s : Option (S A)) :=
  ncfg s c.tapes.inputPos (mem c) (ptr c) []
def live (c : Source A x) (active : Bool) := embed c (c.tapes.state.map fun q => (phase active,q))
def blank (c : Source A x) := ∀ o, (c.channels o).answer = []
theorem no_read (c : Source A x) (h : blank c) : c.answerSymbols = fun _ => none := by
  funext o
  simp [Config.answerSymbols,Channel.answerSymbol,h o]
theorem mem_read (c : Source A x) : (fun i : Fin A.tapes => mem c i.castSucc (ptr c i.castSucc)) =
    c.tapes.workTapeSymbols := by funext i; simp [mem,ptr,Cfg.workTapeSymbols]
theorem sim_step (c : Source A x) (active b : Bool) (q : Fin A.states) (hq : c.tapes.state=some q)
    (hb : blank c) (a : Turing.Action A.tapes Bool (Fin A.states))
    (sy : Fin 3 → Option Bool) (mv : Fin 3 → SignType)
    (htr : A.machine.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b = .step a sy mv) :
    stepB (core A) b (live c active) = live (c.step a sy mv) active := by
  unfold live embed
  rw [hq,Option.map_some]
  rw [stepB_ncfg (core A) b _ _ _ _ _ a.inputTape
    (Fin.lastCases ((sy 1).map some,if (sy 1).isSome then 1 else 0) a.workTapes) none
    (a.state.map fun t => (phase active,t))]
  swap
  · rw [no_read c hb] at htr
    cases active <;> simp only [core,instruction,phase, Bool.false_eq_true,ite_false,ite_true,
      show (0 : Fin 7).val=0 from rfl,show (1 : Fin 7).val=1 from rfl] <;>
      change (match A.machine.tr q c.tapes.inputSymbol _ _ b with | .step _ _ _ => _ | .query _ _ => _) = _ <;>
      rw [mem_read,htr]
  congr 1
  · funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · cases h : sy 1 <;> simp [mem,ptr,buf,Config.step,Compose.upd,h,CoinLog.tapeOfList_append_length]
    · simp only [mem,ptr,Fin.lastCases_castSucc,Config.step,Turing.Action.apply,Compose.upd]
      cases (a.workTapes j).1 <;> rfl
  · funext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · cases h : sy 1 <;> simp [ptr,buf,Config.step,h]
    · simp [ptr,Config.step,Turing.Action.apply]

theorem sim_query (c : Source A x) (active b : Bool) (q t : Fin A.states)
    (hq : c.tapes.state=some q) (hb : blank c) (o : Fin 3)
    (htr : A.machine.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b = .query o t) :
    stepB (core A) b (live c active) = embed c (some
      (if o=1 then (if active then 4 else 2) else phase (active || decide (o=0)),t)) := by
  unfold live embed; rw [hq,Option.map_some]
  rw [stepB_ncfg (core A) b _ _ _ _ _ 0 (fun _ => (none,0)) none (some (if o=1 then (if active then 4 else 2) else phase (active || decide (o=0)),t))]
  · simp [Compose.upd,moveInputPos_zero]
  · rw [no_read c hb] at htr
    cases active <;> simp only [core,instruction,phase, Bool.false_eq_true,ite_false,ite_true,
      show (0 : Fin 7).val=0 from rfl,show (1 : Fin 7).val=1 from rfl] <;>
      change (match A.machine.tr q c.tapes.inputSymbol _ _ b with | .step _ _ _ => _ | .query _ _ => _) = _ <;>
      rw [mem_read,htr] <;> split_ifs <;> simp_all

noncomputable def blankO (q : Q3) (b : Bool) : PMF (List Bool × Bool) := PMF.pure ([],b || decide (q.1=0))
def cut (q : Q3) (b : Bool) := decide (q.1=1) && b
def readCandidate {α : Type} : Split.Outcome Q3 (List Bool) Bool α → Option (List Bool)
  | .inl _ => none
  | .inr (q,_,_) => some q.2

theorem split_candidate {α : Type} (P : Split.Prog Q3 (List Bool) α) (active : Bool) :
    PasswordChannels.candidate P active = (Split.splitRun blankO cut P active).map readCandidate := by
  induction P using PFunctor.FreeM.induction generalizing active with
  | pure u => change PMF.pure none = (PMF.pure _).map readCandidate; rw [PMF.pure_map]; rfl
  | lift_bind op k ih =>
    rw [← PFunctor.FreeM.liftBind_eq]
    cases op with
    | inl u =>
      simp only [PasswordChannels.candidate,Split.splitRun,PMF.map_bind]
      congr 1; funext i; exact ih i active
    | inr q =>
      obtain ⟨o,w⟩ := q
      by_cases h : o = 1 ∧ active
      · simp [PasswordChannels.candidate,Split.splitRun,cut,h.1,h.2,readCandidate]
      · simp [PasswordChannels.candidate,Split.splitRun,cut,h,blankO,ih]

open CoinLog in
theorem captured (c : Source A x) (q : Fin A.states) (t : ℕ) (test : List Bool → Bool)
    (ht : 2*(buf c).length+3 ≤ t) :
    ((contLaw (core A) t (embed c (some (4,q)))).map (fun z => test z.tapes.output)) =
      PMF.pure (test (buf c)) := by
  let F := mem c
  let P := ptr c
  let w := buf c
  have hf : F (Fin.last A.tapes) = tapeOfList w := by simp [F,mem,w]
  have hp : P (Fin.last A.tapes) = w.length := by simp [P,ptr,w]
  have h1 := rewind_path A q c.tapes.inputPos F P [] w hf hp
  have h2 := emit_path A q c.tapes.inputPos F P [] w hf
  have total := detPath_trans _ _ _ _ _ _ _ h1 h2
  let rest := t-(w.length+2+(w.length+1))
  have he : t=rest+(w.length+2+(w.length+1)) := by dsimp [rest,w];omega
  change ((contLaw (core A) t (ncfg (some (4,q)) c.tapes.inputPos F P [])).map _) = _
  rw [he,contLaw_detPath _ _ _ _ _ _ total]
  unfold contLaw
  simp only [PMF.map_comp]
  apply Glue.map_eq_pure_of_support
  intro cs _
  simp only [Function.comp_apply]
  rw [runClosed_halted _ _ _ (show (ncfg (none : Option (S A)) c.tapes.inputPos F (Function.update P (Fin.last _) (w.length : ℤ)) ([]++w)).tapes.state = none from rfl)]
  simp [w]

theorem receive_same (c : Source A x) (t : Fin A.states) (o : Fin 3) (h : o ≠ 1)
    (s : Option (S A)) : embed (c.receive o t []) s = embed c s := by
  unfold embed mem ptr buf; simp [Config.receive,Ne.symm h]

theorem cleared (c : Source A x) (t : Fin A.states) :
    DetPath (core A) (fun _ => false) ((buf c).length+2)
      (embed c (some (2,t))) (live (c.receive 1 t []) false) := by
  have he := erase_path A t c.tapes.inputPos (mem c) (ptr c) [] (buf c)
    (by simp [mem]) (by simp [ptr])
  convert he using 1 <;> first | rfl | skip
  unfold live embed
  congr 1
  · funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [mem,buf,Config.receive]
  · funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [ptr,buf,Config.receive]

open CoinLog
noncomputable def sourceWin (c : Source A x) (f : ℕ) (active : Bool) (test : List Bool → Bool) :=
  ((Split.splitRun blankO cut (progC A.machine f c) active).map
    (fun z => (readCandidate z).any test)) true
noncomputable def targetWin (d : Config (A.tapes+1) Bool (S A) Empty x) (t : ℕ)
    (test : List Bool → Bool) := ((contLaw (core A) t d).map (fun z => test z.tapes.output)) true

theorem domination (test : List Bool → Bool) (f : ℕ) (c : Source A x) (active : Bool)
    (t : ℕ) (hb : blank c) (budget : 5*f+2*(buf c).length+5 ≤ t) :
    sourceWin c f active test ≤ targetWin (live c active) t test := by
  have done (u : List Bool) (b : Bool) : Split.splitRun blankO cut (pure u) b = PMF.pure (.inl (u,b)) := rfl
  induction f generalizing c active t with
  | zero => simp [sourceWin,progC_zero,done,readCandidate]
  | succ f ih =>
    cases hq : c.tapes.state with
    | none => simp [sourceWin,progC_halted _ _ _ hq,done,readCandidate]
    | some q =>
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
      unfold sourceWin targetWin
      rw [splitRun_progC_succ _ _ _ _ _ _ hq,contLaw_succ,PMF.map_bind,PMF.map_bind,
        PMF.bind_apply,PMF.bind_apply]
      apply tsum_le_tsum
      intro b
      apply mul_le_mul_right
      unfold splitAfter stepO
      cases htr : A.machine.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols b with
      | step a sy mv =>
        simp only
        rw [sim_step c active b q hq hb a sy mv htr]
        apply ih
        · exact hb
        · have hlen : (buf (c.step a sy mv)).length ≤ (buf c).length+1 := by
            change ((buf c)++(sy 1).toList).length ≤ _; cases sy 1 <;> simp
          omega
      | query o nx =>
        rw [sim_query c active b q nx hq hb o htr]
        have hr : blank (c.receive o nx []) := by
          intro i; by_cases h : i=o <;> simp [Config.receive,h,hb i]
        by_cases ho : o=1
        · subst o; cases active
          · simp only [cut,decide_true,Bool.true_and,Bool.false_eq_true,ite_false,
              blankO,PMF.pure_bind,Bool.false_or,ite_true]
            have ht : (buf c).length+2 ≤ t := by omega
            rw [show t=t-((buf c).length+2)+((buf c).length+2) by omega,
              contLaw_detPath _ _ _ _ _ _ (cleared c nx)]
            apply ih _ false _ hr
            rw [show buf (c.receive 1 nx []) = [] by simp [buf,Config.receive]]; simp only [List.length_nil]; omega
          · have ht : 2*(buf c).length+3 ≤ t := by omega
            simp [cut,readCandidate,captured c nx t test ht,buf]
        · simp only [cut,ho,decide_false,Bool.false_and,Bool.false_eq_true,ite_false,blankO,PMF.pure_bind]
          have hl : live (c.receive o nx []) (active || decide (o=0)) =
              embed c (some (phase (active || decide (o=0)),nx)) := receive_same c nx o ho _
          rw [← hl]; apply ih _ _ _ hr
          have eq : buf (c.receive o nx []) = buf c := by simp [buf,Config.receive,Ne.symm ho]
          rw [eq];omega

theorem initial_live (A : Machine 3) (x : List Bool) :
    live (A.machine.initialConfig x) false = (core A).initialConfig x := by
  apply Config.ext _ (funext fun e => e.elim)
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> try rfl
  · funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [live,embed,ncfg,mem,buf,MultiTapeMachine.initialConfig,Cfg.init]
  · funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [live,embed,ncfg,ptr,buf,MultiTapeMachine.initialConfig,Cfg.init]

theorem machine_law (A : Machine 3) (x : List Bool) (test : List Bool → Bool) :
    ((PasswordChannels.candidate (A.machine.runOracle A.time x) false).map (fun z => z.any test)) true ≤
      ((machine A).run x |>.map test) true := by
  have h := domination test A.time (A.machine.initialConfig x) false (5*A.time+5)
    (fun _ => rfl) (by simp [buf,MultiTapeMachine.initialConfig])
  rw [sourceWin,targetWin,progC_init,initial_live] at h
  rw [split_candidate,PMF.map_comp,machine, Machine.run_ofPTM,MultiTapePTM.runClosed_eq_map,
    ProbComp.eval_map,PMF.map_comp]
  rw [contLaw_eq_eval] at h
  exact h

theorem capture_gain (p : ID.Params) (n m : ℕ) (digest : List Bool → List Bool)
    (width : ∀ w, w.length=n → (digest w).length=m) (A : Machine 3) :
    (PasswordChannels.guessLaw p n digest A true).toReal ≤
      (PasswordID.inversion n digest).gain (inverter p m A) := by
  classical
  simp only [PasswordID.inversion,Problem.gain,Machine.solveProb]
  apply ENNReal.toReal_mono
  · apply ne_top_of_le_ne_top ENNReal.one_ne_top
    refine (tsum_le_tsum (fun z => mul_le_of_le_one_right' ?_)).trans_eq (PMF.tsum_coe _)
    exact (PMF.toOuterMeasure_mono _ (Set.subset_univ _)).trans
      (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (Set.subset_univ _)))
  rw [PasswordChannels.guessLaw,PMF.bind_apply,NumberKit.tsum_map_mul _ _
    (fun z : List Bool × Set (List Bool) => ((inverter p m A).run z.1).toOuterMeasure z.2)]
  apply tsum_le_tsum
  intro pw
  by_cases hp : pw ∈ (uniformWord n).support
  · apply mul_le_mul_right
    have hm := width pw (BitString.length_of_mem_support_uniformList hp)
    rw [inverter,Machine.run_andThenLin,input_run _ _ _ hm,PMF.pure_bind]
    have h := machine_law A (encodeTuple [ID.paramsWord p,digest pw])
      (PasswordChannels.validGuess n digest (digest pw))
    refine h.trans_eq ?_
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    congr 1; ext w; simp [PasswordChannels.validGuess]
  · simp [(PMF.apply_eq_zero_iff ..).mpr hp]

def overhead : ℕ := 500000*(GGMHM.KM+6*3^42*65*241)*126

theorem factor_eq (p : ID.Params) (m : ℕ) :
    factor p m = overhead * (PasswordMoves.paramLen p+6*m+5)^2 := by
  unfold factor overhead inputP PasswordMoves.paramLen
  simp only [SigabaNeo.Tape.Prog.pcount,SigabaNeo.Tape.Prog.pcount_putW,ElGamalM.pcount_frmN]
  ring

theorem direct_secure (p : ID.Params) (n m k : ℕ) (hash : Machine) (digest : List Bool → List Bool)
    (law : ∀ w, w.length=n → hash.run w = PMF.pure (digest w))
    (width : ∀ w, w.length=n → (digest w).length=m)
    (hard : (PasswordID.inversion n digest).HardAt k)
    (budget : (2 : ℝ)^p.secBits * (overhead * (PasswordMoves.paramLen p+6*m+5)^2 : ℕ) ≤ 2^k) :
    ID.Secure p (PasswordProtocol.implementation p n m hash) ID.Attack.direct := by
  intro A
  have hp := PasswordProtocol.protocol p n m hash digest law width
  apply NumberKit.winBits_of_reduction (c := 1) (δ := 0) (by norm_num) (by norm_num)
    (Machine.one_le_cost A) _ (inverter_cost p m A) (hard _)
  · simpa [factor_eq] using budget
  · simpa using (PasswordReachable.secure_law hp A).trans (capture_gain p n m digest width A)

end Foundations.PasswordCapture
