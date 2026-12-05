import Definitions.Def_Foundations_FSOnlineTerminalTape
import Definitions.Def_Foundations_FSOnlineBound

/-! # Soundness bound for the full dispatched ROM verifier service
Both ports of the randomized guest machine use the physical cache probes,
installations and terminal packet tapes. A single capacity, fixed to the guest
clock before execution, bounds both services. The equality preserves the entire
joint output and the winning probability with its dyadic position loss. -/
namespace Foundations.FSOnlineVerifierRun
open Cslib SigabaNeo ROM SigmaProtocol FSSavedRun FSHistorySound FSSoundDispatch FiatShamirROMSound FSFinalPort ROMHashImpl
abbrev Q := Fin 2 × Word
variable (h : ROM.Params) (A : Machine 1) (v : Word → PMF Word)
noncomputable def service (N : ℕ) (q : Q) (s : St) :=
  match q.2.reverse with
  | _::sel::ws => if q.1=0 then FSOnlineExecution.selected h v N sel (0,ws.reverse) s
    else FSOnlineTerminalTape.terminal h A v N N sel ws.reverse s
  | _ => PMF.pure ([],s)
private theorem sizeLookup (s : ROM.State) (hs : Sized h s) (q c : Word) (hit : s.table.lookup q=some c) :
    c.length≤h.outLen := by
  obtain ⟨a,b,e,_⟩ := List.lookup_eq_some_iff.mp hit
  exact (hs (q,c) (e ▸ List.mem_append_right a (List.mem_cons_self ..))).le

private theorem step (N : ℕ) (q : Q) (s : St) (fit : q.2.length≤N) (ok : FSLocalHash.Good h N s.1) (sz : Sized h s.1)
    (width : FSOnlineExecution.Width h v) : service h A v N q s=FSOnlineSound.service h A v q s := by
  unfold service FSOnlineSound.service
  cases e : q.2.reverse with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons sel ws =>
      have hl := congrArg List.length e
      by_cases zero : q.1=0
      · simpa only [zero,ite_true] using (FSOnlineExecution.correct h v N sel (0,ws.reverse) s ok width)
      · simpa only [zero,ite_false] using (FSOnlineTerminalTape.law h A v N N sel ws.reverse s (by simp at hl ⊢;omega) ok width (sizeLookup h _ sz))

private theorem growReply (i : ℕ) (sel : Bool) (q : Port) (s : St) (a : Word × St) (ok : FSLocalHash.Good h i s.1)
    (sz : Sized h s.1) (width : FSOnlineExecution.Width h v) (mem : a∈(reply h v sel q s).support) :
    FSLocalHash.Good h (i+1) a.2.1 ∧ Sized h a.2.1 := by
  have hy : (a.1,a.2.1) ∈ (O h q s.1).support := by
    unfold reply at mem
    split at mem
    · rename_i hit
      obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
      rw [draw h q s.1 (Bool.and_eq_true_iff.mp hit).2]
      exact (PMF.mem_support_map_iff ..).mpr ⟨c,BitString.mem_support_uniformList_iff.mpr (width _ _ hc),rfl⟩
    · obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem;exact hr
  refine ⟨FSLocalHash.grow h q s.1 i ok _ hy,?_⟩
  by_cases fit : q.2.length≤h.maxInput
  · exact (reply_size h true _ _ fit sz _ hy).2
  · obtain e := (PMF.mem_support_pure_iff ..).mp (show (a.1,a.2.1)∈(PMF.pure ([],record true s.1 q.2)).support by simpa [O,ROM.hash,fit] using hy)
    rw [show a.2.1=record true s.1 q.2 from congrArg Prod.snd e];exact sz

private theorem grow (i : ℕ) (q : Q) (s : St) (a : Word × St) (ok : FSLocalHash.Good h i s.1)
    (sz : Sized h s.1) (width : FSOnlineExecution.Width h v) (mem : a∈(FSOnlineSound.service h A v q s).support) :
    FSLocalHash.Good h (i+1) a.2.1 ∧ Sized h a.2.1 := by
  have same (eq : a.2=s) : FSLocalHash.Good h (i+1) a.2.1 ∧ Sized h a.2.1 := by rw [eq];exact ⟨FSLocalHash.mono h (by omega) ok,sz⟩
  unfold FSOnlineSound.service at mem
  cases e : q.2.reverse with
  | nil => simp [e] at mem;exact same (congrArg Prod.snd mem)
  | cons tag rest =>
    cases rest with
    | nil => simp [e] at mem;exact same (congrArg Prod.snd mem)
    | cons sel ws =>
      simp only [e] at mem
      split at mem
      · exact growReply h v _ _ _ _ _ ok sz width mem
      · unfold FSOnlineSound.terminal FSNativeSession.finish at mem
        cases cand : candidate ws.reverse with
        | none => simp [cand] at mem;exact same (congrArg Prod.snd mem)
        | some yz =>
          obtain ⟨y,t,z⟩ := yz
          simp only [cand,ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,PMF.map_comp] at mem
          obtain ⟨r,hr,rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
          exact growReply h v i sel _ s r ok sz width hr

theorem run {α : Type} (N : ℕ) (P : Split.Prog Q Word α) {k : ℕ} (budget : P.IsQueryBounded k)
    (lim : P.QueriesSatisfy fun q => q.2.length≤N) (i : ℕ) (room : i+k≤N) (s : St)
    (ok : FSLocalHash.Good h i s.1) (sz : Sized h s.1) (width : FSOnlineExecution.Width h v) :
    ProbOracleComp.runWith (service h A v N) P s=ProbOracleComp.runWith (FSOnlineSound.service h A v) P s := by
  induction budget generalizing i s with
  | pure => rfl
  | liftBind op k _ _ ih =>
    obtain ⟨head,tail⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp lim
    cases op with
    | inl u =>
      change ProbOracleComp.runWith _ (.liftBind (.inl u) k) _=ProbOracleComp.runWith _ (.liftBind (.inl u) k) _
      rw [Split.runWith_liftBind_inl,Split.runWith_liftBind_inl];apply congrArg (PMF.bind _);funext x
      exact ih x (tail x) i room s ok sz
    | inr q =>
      let U : Split.Prog Q Word α := .liftBind (.inr q) k
      change ProbOracleComp.runWith _ U s=ProbOracleComp.runWith _ U s
      dsimp only [U]
      rw [Split.runWith_liftBind_inr,Split.runWith_liftBind_inr,step h A v N q s head (FSLocalHash.mono h (by omega) ok) sz width]
      apply Probability.PMF.bind_congr_on_support;intro a ha
      obtain ⟨good,size⟩ := grow h A v i q s a ok sz width ha
      exact ih a.1 (tail a.1) (i+1) (by simp at room;omega) a.2 good size

theorem machine_eq (k : ℕ) (x : Word) (width : FSOnlineExecution.Width h v) :
    let M := FSOnlineSound.machine h A k
    M.runWith (service h A v M.time) x (empty,none)=M.runWith (FSOnlineSound.service h A v) x (empty,none) := by
  intro M
  obtain ⟨hb,hl⟩ := Turing.MultiTapePTM.query_bounds_runOracle M.machine M.time x
  exact run _ _ _ _ _ hb hl 0 (by omega) _ (FSLocalHash.initial h) (sized_empty h) width

theorem soundness (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig) (params : NIProof.Params)
    (J : ROMNIProof.Implementation) (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) :
    let k := Nat.clog 2 (A.time+1)
    let M := FSOnlineSound.machine h A k
    (ROMNIProof.experiment h R params J A).toOuterMeasure {r | r.2=[true] ∧ ∃ y : R.Y,r.1=some (R.encY y) ∧ ¬R.InL y} ≤
    (2^k : ℕ)*(M.runWith (service h A (fun _ => uniformWord p.chalLen) M.time) (NIProof.paramsWord R params) (empty,none)).toOuterMeasure (FSOnlineBound.wins R p I) := by
  intro k M
  rw [machine_eq h A _ k _ (fun _ _ hc => (BitString.length_of_mem_support_uniformList hc).trans len.symm)]
  exact FSOnlineBound.stable h R p I params J law len A
end Foundations.FSOnlineVerifierRun
