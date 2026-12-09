import Definitions.Def_Foundations_RejectionCIRaw
import Definitions.Def_Foundations_RejectionCISecurity

/-! Theorem 9.1, equation (9.3). Charge only encryption queries of the
source machine. Arbitrary host replies and state changes on malformed
queries are allowed. Transcript length characterizes the syntactic oracle
query bound, so these bounds apply on every execution path. -/
namespace Foundations.RejectionCICalls
open SigabaNeo Cslib RejectionGuess AuthenticatedRejection

def price {n : ℕ} (q : Fin n × W) : ℕ := if q.1.val = 0 then 1 else 0

def Grows {n : ℕ} {σ : Type} (O : Fin n × W → StateT σ PMF W) (f : σ → ℕ)
    (c : Fin n × W → ℕ) : Prop :=
  ∀ q s r, r ∈ (O q s).support → f r.2 ≤ f s + c q

theorem grows_program {n : ℕ} {σ α : Type} (O : Fin n × W → StateT σ PMF W)
    (f : σ → ℕ) (c : Fin n × W → ℕ) (h : Grows O f c)
    (P : ProbOracleComp (fun _ : Fin n × W => W) α) (N : ℕ)
    (hc : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) c) P N)
    (s : σ) (r : α × σ) (hr : r ∈ (ProbOracleComp.runWith O P s).support) :
    f r.2 ≤ f s + N := by
  induction hc generalizing s with
  | pure a n =>
    rw [ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff] at hr; subst r; simp
  | liftBind q cont n _ ih =>
    rcases q with k | q
    · change r ∈ (ProbOracleComp.runWith O (.liftBind (.inl k) cont) s).support at hr
      rw [Split.runWith_liftBind_inl,PMF.mem_support_bind_iff] at hr
      obtain ⟨i,_,hi⟩ := hr
      exact ih i s hi
    · change r ∈ (ProbOracleComp.runWith O (.liftBind (.inr q) cont) s).support at hr
      rw [Split.runWith_liftBind_inr,PMF.mem_support_bind_iff] at hr
      obtain ⟨a,ha,hb⟩ := hr
      have h1 := h q s a ha
      have h2 := ih a.1 a.2 hb
      change _ ≤ _ + (n+c q)
      omega

theorem trace {σ : Type} (O : Fin 1 × W → StateT σ PMF W) :
    Grows (OracleComp.withTranscript O) (fun s => s.2.length) (fun _ => 1) := by
  rintro q ⟨s,t⟩ r hr
  rw [OracleComp.withTranscript,PMF.mem_support_map_iff] at hr
  obtain ⟨a,_,rfl⟩ := hr
  simp

noncomputable def clipped {σ : Type} (p : Cipher.Params) (b : Bool) (L : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) : Fin 1 × W → StateT σ PMF W :=
  fun q s => (RejectionCIAdapter.host p b O q s).map fun r => (r.1.take L,r.2)

theorem adapt_raw {σ : Type} (p : Cipher.Params) (b : Bool) (L : ℕ) (C : Machine 1)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    (RejectionCIMachine.adapt p b L C).runWith O x u = C.runWith (clipped p b L O) x u := by
  let G := clipped p b L O
  let H : Fin 1 × W → StateT (Unit × σ) PMF W := fun q s =>
    (G q s.2).map fun r => (r.1,(),r.2)
  have h := InlineFwd.runWith_fwdMachine (fun _ => RejectionCIAdapter.routine p b C.time L) C []
    (RejectionCIAdapter.clock p b C.time L) L O (fun _ : Unit => []) (fun _ => True) H (fun _ => le_rfl)
    (by intro o q s hq _; fin_cases o
        convert RejectionCIAdapter.raw O p b C.time L q hq using 1
        funext z; simp [G,H,clipped,PMF.map_comp,Function.comp_def])
    (by intro o q s z _ _ r hr
        simp only [H,G,clipped,PMF.map_comp,PMF.mem_support_map_iff] at hr
        obtain ⟨v,_,rfl⟩ := hr
        exact ⟨trivial,List.length_take_le ..⟩) () trivial rfl x u
  have e := Relay.runWith_stateMap G H (fun z => ((),z)) (fun _ _ => rfl) (C.machine.runOracle C.time x) u
  unfold RejectionCIMachine.adapt
  rw [h]
  unfold Machine.runWith
  rw [e,PMF.map_comp]
  exact PMF.map_id _

theorem clipped_grows {σ : Type} (p : Cipher.Params) (b : Bool) (L : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (f : σ → ℕ) (h : Grows O f (fun _ => 1)) : Grows (clipped p b L O) f (fun _ => 1) := by
  intro q s r hr
  rw [clipped,PMF.mem_support_map_iff] at hr
  obtain ⟨a,ha,rfl⟩ := hr
  exact h _ s a ha

theorem raw_grows {σ : Type} (p : Cipher.Params) (one : Bool) (Q L : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (f : σ → ℕ) (h : Grows O f (fun _ => 1)) :
    Grows (RejectionCIRaw.joint p one Q L O) (fun s => f s.2) price := by
  rintro ⟨i,w⟩ ⟨cs,s⟩ r hr
  fin_cases i <;> simp only [RejectionCIRaw.joint,Fin.isValue,price] at hr ⊢
  · simp only [Fin.zero_eta,ite_true,PMF.mem_support_map_iff] at hr
    obtain ⟨a,ha,rfl⟩ := hr
    exact h _ s a ha
  · simp at hr
    subst r; simp

theorem raw_length {σ : Type} (p : Cipher.Params) (one : Bool) (Q L : ℕ)
    (O : Fin 1 × W → StateT σ PMF W) (hl : 1 ≤ L)
    (q : Fin 2 × W) (s : History × σ) (r : W × History × σ)
    (hr : r ∈ (RejectionCIRaw.joint p one Q L O q s).support) : r.1.length ≤ L := by
  rcases s with ⟨cs,z⟩
  simp only [RejectionCIRaw.joint] at hr
  split at hr
  · rw [PMF.mem_support_map_iff] at hr
    obtain ⟨a,ha,rfl⟩ := hr
    split <;> simp [List.length_take_le]
  · rw [PMF.mem_support_pure_iff] at hr; subst r
    unfold RejectionRouter.rejectWord; split <;> simp_all

theorem phase_grows {σ : Type} (T : ℕ) (O : Fin 2 × W → StateT σ PMF W)
    (f : σ → ℕ) (h : Grows O f price) :
    Grows (RejectionCIWrapper.joint T O) (fun s => f s.2) price := by
  rintro ⟨o,q⟩ ⟨s,z⟩ r hr
  simp only [RejectionCIWrapper.joint] at hr
  split at hr
  · rw [PMF.mem_support_map_iff] at hr
    obtain ⟨a,ha,rfl⟩ := hr
    exact h _ z a ha
  · rw [PMF.mem_support_pure_iff] at hr; subst r
    exact Nat.le_add_right ..

theorem cpa (p : Cipher.Params) (one : Bool) (Te : ℕ) (A : Machine 2) (x : W) (N : ℕ)
    (hN : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) price) (A.machine.runOracle A.time x) N) :
    let B := RejectionCPA.machine p one Te A
    (B.machine.runOracle B.time x).IsQueryBounded N := by
  apply ProbOracleComp.isQueryBounded_of_length_transcript_le
  intro σ O s s' result tr hr
  let H := OracleComp.withTranscript O
  change (_,s',tr) ∈ ((RejectionCPA.machine p one Te A).runWith H x (s,[])).support at hr
  rw [RejectionCIRaw.run,PMF.mem_support_map_iff] at hr
  obtain ⟨a,ha,e⟩ := hr
  have hh := grows_program _ _ _ (raw_grows p one _ _ H _ (trace O)) _ N hN ([],s,[]) a ha
  simpa [← congrArg (fun t : W × σ × OracleComp.Transcript (fun _ : Fin 1 × W => W) => t.2.2.length) e] using hh

theorem ci (p : Cipher.Params) (one b : Bool) (Te : ℕ) (A : Machine 2) (j : ℕ) (x : W) (N : ℕ)
    (hN : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) price) (A.machine.runOracle A.time x) N) :
    let B := RejectionCIMachine.machine p one b Te A j
    (B.machine.runOracle B.time x).IsQueryBounded N := by
  apply ProbOracleComp.isQueryBounded_of_length_transcript_le
  intro σ O s s' result tr hr
  let H := OracleComp.withTranscript O
  let L := Te+1
  let G := clipped p b L H
  let D := RejectionCIDriver.machine A L
  let F := RejectionCIWrapper.machine D A.time L j
  let R := RejectionCIRaw.joint p one F.time L G
  let J := RejectionCIWrapper.joint A.time R
  let initial : RejectionCIPhase.Phase × History × σ × OracleComp.Transcript (fun _ : Fin 1 × W => W) :=
    (.inl j,[],s,[])
  let weight := fun v : RejectionCIPhase.Phase × History × σ × OracleComp.Transcript (fun _ : Fin 1 × W => W) => v.2.2.2.length
  have hg := clipped_grows p b L H _ (trace O)
  have hR := raw_grows p one F.time L G _ hg
  have hJ : Grows J weight price := phase_grows _ R _ hR
  change (_,s',tr) ∈ ((RejectionCIMachine.machine p one b Te A j).runWith H x (s,[])).support at hr
  rw [RejectionCIMachine.machine,adapt_raw,RejectionCIRaw.run,RejectionCIWrapper.run D A.time L j R
    (raw_length p one F.time L G (by omega)),PMF.map_comp,PMF.mem_support_map_iff] at hr
  obtain ⟨a,ha,he⟩ := hr
  change a ∈ (D.runWith J x initial).support at ha
  have hlast (w st r) (hr' : r ∈ (J (Fin.last 3,w) st).support) : r.1.length ≤ A.time := by
    rcases st with ⟨phase,z⟩
    simp [J,RejectionCIWrapper.joint,Fin.last] at hr'
    subst r; exact List.length_take_le ..
  let K := fun q : Fin 3 × W => J (q.1.castSucc,q.2)
  change a ∈ ((OutQ.outQuery (HashSignS.clk A A.time L) A.time).runWith J x initial).support at ha
  rw [OutQ.runWith_outQuery _ _ J _ _
      (HashSignS.halts_clk A A.time L K x initial) hlast,
      HashSignS.runWith_clk,PMF.mem_support_bind_iff] at ha
  obtain ⟨v,hv,hf⟩ := ha
  have hcut : Grows (HashSignS.cutO A.time L K) weight price := by
    intro q st r h
    rw [HashSignS.cutO,PMF.mem_support_map_iff] at h
    obtain ⟨a,ha,rfl⟩ := h
    exact hJ _ _ a ha
  have hh := grows_program _ _ _ hcut _ N hN initial v hv
  have hl := hJ _ _ _ hf
  change weight a.2 ≤ weight v.2 + 0 at hl
  have hlen : weight a.2 = tr.length := congrArg (fun t : W × σ × OracleComp.Transcript (fun _ : Fin 1 × W => W) => t.2.2.length) he
  change weight v.2 ≤ 0+N at hh
  omega

end Foundations.RejectionCICalls
