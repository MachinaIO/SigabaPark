import Definitions.Def_Foundations_ThresholdCCARequestGate
import Definitions.Def_Foundations_ThresholdCCAVectorGate
import Definitions.Def_Foundations_ThresholdCCABranch

/-! # Complete routing of active, rejected, replayed and malformed CCA requests -/
namespace Foundations.ThresholdCCAPortRouting
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine CSM EtMR QueryPhase
open GenericThresholdSig (Word)
open ThresholdCCABranch (Cert)
open GenericThresholdDecC.Hybrid (ChallengeLog)
open ThresholdCCAIngress (live)
abbrev Port (Mc : Machine) := Relay.FwdRoutine (nT Mc) 2

noncomputable def branch (Mc : Machine) (T B : ℕ) (P : Prog 42) (yes no : Port Mc) : Port Mc :=
  fwdF (ThresholdCCABranch.engine Mc T P yes.machine no.machine) (ThresholdCCABranch.clock T B yes.time no.time P)

noncomputable def halt (Mc : Machine) : Port Mc := fwdF (MultiTapePTM.ofDeterministic (Tape.haltTM (nT Mc))) 1

def nullVector (n : ℕ) := encodeTuple (List.replicate n ([] : Word))

noncomputable def malformed (Mc : Machine) (n T B : ℕ) : Port Mc :=
  ThresholdPaddedPort.routine 2 Mc T B (putW 1 (nullVector n))

noncomputable def reply {τ : Type} (Mc : Machine) (q a st : Word) : τ → PMF (Store (nT Mc) × τ) :=
  fun u => PMF.pure (Inline.layout q a st,u)

theorem stopped {τ : Type} (O : GenericThresholdDecC.Adaptive.Host τ) (Mc : Machine) (q st : Word) :
    Cert O Mc (halt Mc).machine (halt Mc).time q st (reply Mc q [] st) := by
  refine ⟨pure (G Mc q (lv [] st)),Tape.runsWords_of_runFrom (Tape.haltTM_runFrom [] _ []),?_⟩
  funext u;simp [reply,layout_G,ProbOracleComp.runWith_pure]

theorem malformed_run {τ : Type} (O : GenericThresholdDecC.Adaptive.Host τ) (Mc : Machine) (n T B : ℕ)
    (q st : Word) (hq : q.length≤T) (ht : T≤B) (hs : st.length≤B) :
    let H := malformed Mc n T B
    Cert O Mc H.machine H.time q st (reply Mc q (nullVector n) st) := by
  intro H
  let P : Prog 42 := putW 1 (nullVector n)
  have first := at_take 2 Mc T q st
  rw [List.take_of_length_le (hq.trans (Nat.le_succ T))] at first
  have f := fits_upd (fits_lv (a:=[]) (w:=st) (B:=B) (by simp) hs) 39 (hq.trans ht)
  have lf : (ThresholdPaddedPort.lifted P).LoopFree := ⟨trivial,trivial,loopFree_putW ..,trivial⟩
  have cf : (ThresholdPaddedPort.lifted P).CoinFree := by
    have h := coinFree_putW (1:Fin 42) (nullVector n)
    simpa [ThresholdPaddedPort.lifted,P,CoinFree,coinFreeB] using h
  have localRun := at_view 2 Mc _ lf cf B q _ f
  have act : P.run (ThresholdSetupPacket.table q [] st)=ThresholdSetupPacket.table q (nullVector n) st := by
    rw [show P=putW 1 (nullVector n) from rfl,run_putW]
    funext i;fin_cases i <;> rfl
  rw [ThresholdPaddedPort.lifted_run _ _ _ _ _ act] at localRun
  refine ⟨_,thenPure first localRun,?_⟩
  funext u;simp [reply,layout_G,ProbOracleComp.runWith_pure]

noncomputable def guarded (p : ThresholdDec.Params) (enc : Bool) (Mc : Machine) (T B K : ℕ) (yes : Port Mc) :=
  branch Mc T B (ThresholdCCARequestGate.gate p enc T)
    (branch Mc T B (ThresholdCCAJournalGate.gate enc B K) yes (halt Mc)) (halt Mc)

noncomputable def opening (p : ThresholdDec.Params) (b : ℕ) (Mc : Machine) (T B K : ℕ) (yes : Port Mc) :=
  guarded p false Mc T B K (branch Mc T B (ThresholdCCAVectorGate.code T p.n b) yes (malformed Mc p.n T B))

theorem rejection {τ : Type} (O : GenericThresholdDecC.Adaptive.Host τ) (p : ThresholdDec.Params) (enc : Bool)
    (Mc : Machine) (T B K : ℕ) (yes : Port Mc) (q st : Word)
    (hq : q.length≤T) (ht : T≤B) (hs : st.length≤B) (hb : 1≤B)
    (denied : (ThresholdCCARequestGate.active st && ThresholdCCAAdmission.admitted p enc T q)=false) :
    let H := guarded p enc Mc T B K yes
    Cert O Mc H.machine H.time q st (reply Mc q [] st) := by
  intro H
  obtain ⟨lf,cf,_⟩ := ThresholdCCARequestGate.bounds p enc T
  apply ThresholdCCABranch.branch O Mc _ _ _ _ _ _ _ lf cf q st _ hq ht hs hb (ThresholdCCARequestGate.law ..)
  · simp [denied]
  · intro _;exact stopped O Mc q st

theorem live_run {τ : Type} (O : GenericThresholdDecC.Adaptive.Host τ) (p : ThresholdDec.Params) (enc : Bool)
    (Mc : Machine) (T B K : ℕ) (yes : Port Mc) (pk L q c d : Word) (log : ChallengeLog)
    (μ : τ → PMF (Store (nT Mc) × τ)) (hq : q.length≤T) (ht : T≤B) (hb : 1≤B)
    (hs : (live pk L (ThresholdCCAReplay.history log)).length≤B) (syntaxOK : ThresholdCCAAdmission.admitted p enc T q=true)
    (pair : enc=false → q=encodeTuple [c,d]) (hc : c.length≤B) (hd : d.length≤B)
    (hk : log.length≤K) (hw : ∀ z∈log,z.2.length≤B)
    (call : (if enc then decide (log.length<K) else decide (d∉log.map Prod.snd))=true →
      Cert O Mc yes.machine yes.time q (live pk L (ThresholdCCAReplay.history log)) μ) :
    let st := live pk L (ThresholdCCAReplay.history log)
    let H := guarded p enc Mc T B K yes
    Cert O Mc H.machine H.time q st
      (if (if enc then decide (log.length<K) else decide (d∉log.map Prod.snd)) then μ else reply Mc q [] st) := by
  intro st H
  have sizes : pk.length≤B ∧ L.length≤B := by simp [live,GGM.length_encodeTuple'] at hs;omega
  obtain ⟨lf,cf,_⟩ := ThresholdCCARequestGate.bounds p enc T
  have syntaxHit : (ThresholdCCARequestGate.active st && ThresholdCCAAdmission.admitted p enc T q)=true := by simp [st,live,ThresholdCCARequestGate.active,syntaxOK]
  apply ThresholdCCABranch.branch O Mc _ _ _ _ _ _ _ lf cf q st _ hq ht hs hb (ThresholdCCARequestGate.law ..)
  · intro _
    obtain ⟨jl,jc,_⟩ := ThresholdCCAJournalGate.bounds enc B K
    apply ThresholdCCABranch.branch O Mc _ _ _ _ _ _ _ jl jc q st _ hq ht hs hb
      (ThresholdCCAJournalGate.law enc B K pk L q c d log sizes.1 sizes.2 pair hc hd hk hw)
    · intro hit;rw [if_pos hit];exact call hit
    · intro miss;rw [if_neg (by rw [miss];decide)];exact stopped O Mc q st
  · simp [syntaxHit]

theorem vector_run {τ : Type} (O : GenericThresholdDecC.Adaptive.Host τ) (Mc : Machine) (T B n b : ℕ)
    (yes : Port Mc) (c d st : Word) (hq : (encodeTuple [c,d]).length≤T) (ht : T≤B) (hs : st.length≤B) (hb : 1≤B)
    (μ : τ → PMF (Store (nT Mc) × τ))
    (call : GenericThresholdDecC.VectorGuard.check n b c=true → Cert O Mc yes.machine yes.time (encodeTuple [c,d]) st μ) :
    let q := encodeTuple [c,d]
    let H := branch Mc T B (ThresholdCCAVectorGate.code T n b) yes (malformed Mc n T B)
    Cert O Mc H.machine H.time q st (if GenericThresholdDecC.VectorGuard.check n b c then μ else reply Mc q (nullVector n) st) := by
  intro q H
  obtain ⟨lf,cf,_⟩ := ThresholdCCAVectorGate.bounds T n b
  have h : c.length≤T := by simp [GGM.length_encodeTuple'] at hq;omega
  apply ThresholdCCABranch.branch O Mc _ _ _ _ _ _ _ lf cf q st _ hq ht hs hb (ThresholdCCAVectorGate.law T n b st c d h)
  · intro hit;rw [if_pos hit];exact call hit
  · intro miss;simpa [miss] using malformed_run O Mc n T B q st hq ht hs

end Foundations.ThresholdCCAPortRouting
