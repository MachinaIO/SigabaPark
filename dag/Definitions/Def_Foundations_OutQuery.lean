import Definitions.Def_Foundations_InputSubmit

/-!
# Querying the own output on a new channel

A generic machine transformer for reductions whose post-processing needs data that only their
handlers know (e.g. the hash key `Λ` drawn by the signature adversary `B_S` of hash-and-sign,
Boneh–Shoup v0.6, Theorem 13.1, p. 533): `outQuery M La : Machine (ops + 1)` runs `M : Machine ops`
with every bit `M` would write on its output tape appended to the query buffer of a new (last)
channel instead; when `M` halts, it submits that buffer (the output of `M`) on the new channel and
copies the answer (of at most `La` bits) to its output tape.

The transformer needs `M` to **halt within its clock** (`Halts`): it has no clock of its own, and
detects the end of `M` by `M`'s halting instruction. Its clock is `M.time + La + 2`.

## The machine (`oqPTM M`)

The work tapes are those of `M`; the states are `S ⊕ Fin 2`:

* `inl q`: `M`'s instruction for `q` (`redir`): its output symbol goes to the last channel's
  buffer, its channels are the first `ops` ones, and halting becomes the state `inr 0`;
* `inr 0`: submit the last channel's buffer, continue in `inr 1`;
* `inr 1`: copy the answer symbol under the last channel's answer head to the output and move the
  answer head; on the blank after the answer, halt.

A configuration `c` of `M` is simulated by `embO c` (`M`'s output in the last buffer, the output
tape blank, the state `toO c.state`); one step of the machine is one step of `M` (`law_step`).

## Main results

* `Halts M O x s`: every final configuration of `M` against `O` from `s` on `x` is halted;
  `halts_ofPTMOps` for machines given by a fair-coin machine; `law_extend`: a halting machine run
  with a larger clock has the same law.
* **`runWith_outQuery`**: if `M` halts (against the restricted oracle `O ∘ castSucc`) and the
  answers on the last channel have at most `La` bits,
  `(outQuery M La).runWith O x s = (M.runWith (O ∘ castSucc) x s).bind fun r => O (last, r.1) r.2`;
  **`halts_outQuery`**: under the same hypotheses `outQuery M La` halts.
* **`cost_outQuery_le`**: `cost (outQuery M La) ≤ (La + 29) · cost M`.
-/

set_option linter.unusedSectionVars false

namespace Foundations.OutQ

open SigabaNeo Cslib Turing MultiTapeMachine Foundations.QFetch

/-! ### Halting within the clock -/

section Halt

variable {ops : ℕ} {σ : Type}

/-- **Halting within the clock**: every final configuration of `M` on `x` against `O` from `s`
is halted. -/
def Halts (M : Machine ops) (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool)
    (s : σ) : Prop :=
  ∀ f ∈ (ProbOracleComp.runWith O (M.machine.runOracleConfigFrom M.time
    (M.machine.initialConfig x)) s).support, f.1.tapes.state = none

/-- Halting of a machine given by a fair-coin machine. -/
theorem halts_ofPTMOps {k : ℕ} {S : Type} [Fintype S] (m : MultiTapePTM k Bool S (Fin ops))
    (t : ℕ) (O : Fin ops × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ)
    (h : ∀ f ∈ (ProbOracleComp.runWith O (m.runOracleConfigFrom t (m.initialConfig x)) s).support,
      f.1.tapes.state = none) :
    Halts (Machine.ofPTMOps m t) O x s := by
  intro f hf
  have key : ∀ g ∈ (ProbOracleComp.runWith O ((ptmRename m (Fintype.equivFin S)).runOracleConfigFrom
      t ((m.initialConfig x).mapState (Fintype.equivFin S))) s).support,
      g.1.tapes.state = none := by
    intro g hg
    unfold MultiTapePTM.runOracleConfigFrom at hg
    rw [ptmRename_runConfigFrom, ProbOracleComp.runWith_map, PMF.mem_support_map_iff] at hg
    obtain ⟨g', hg', rfl⟩ := hg
    simp [h g' hg']
  exact key f hf

/-- The law of a machine through its final configurations. -/
theorem runWith_eq_map (M : Machine ops) (O : Fin ops × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) :
    M.runWith O x s = (ProbOracleComp.runWith O (M.machine.runOracleConfigFrom M.time
      (M.machine.initialConfig x)) s).map fun f => (f.1.tapes.output, f.2) := by
  unfold Machine.runWith
  rw [MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map]
  rfl

/-- **A halting machine run with a larger clock** has the same final configurations. -/
theorem law_extend (M : Machine ops) (O : Fin ops × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) (h : Halts M O x s) (e : ℕ) :
    ProbOracleComp.runWith O (M.machine.runOracleConfigFrom (M.time + e)
      (M.machine.initialConfig x)) s =
    ProbOracleComp.runWith O (M.machine.runOracleConfigFrom M.time
      (M.machine.initialConfig x)) s :=
  law_add_of_halted _ _ _ _ _ _ h

end Halt

/-! ### The machine -/

section Mach

variable {k ops : ℕ} {S : Type}

/-- The states: `M`'s, the query state `inr 0`, the copy state `inr 1`. -/
abbrev OState (S : Type) : Type := S ⊕ Fin 2

/-- `M`'s state, halting replaced by the query state. -/
def toO : Option S → OState S
  | some q => .inl q
  | none => .inr 0

/-- An instruction of `M` with its output redirected to the last channel. -/
def redir : MultiTapeMachine.Action k Bool S (Fin ops) →
    MultiTapeMachine.Action k Bool (OState S) (Fin (ops + 1))
  | .step a sy mv =>
    .step ⟨a.inputTape, a.workTapes, none, some (toO a.state)⟩ (liftL a.output sy) (liftL 0 mv)
  | .query o nx => .query o.castSucc (.inl nx)

/-- The transitions. -/
def oqTr (M : MultiTapePTM k Bool S (Fin ops)) :
    OState S → Option Bool → (Fin k → Option Bool) → (Fin (ops + 1) → Option Bool) → Bool →
      MultiTapeMachine.Action k Bool (OState S) (Fin (ops + 1))
  | .inl q, inp, work, ans, bit => redir (M.tr q inp work (fun o => ans o.castSucc) bit)
  | .inr i, _, _, ans, _ =>
    if i = 0 then .query (Fin.last ops) (.inr 1)
    else
      (match ans (Fin.last ops) with
        | some b => .step ⟨0, fun _ => (none, 0), some b, some (.inr 1)⟩ (fun _ => none)
            (liftL 1 (fun _ => 0))
        | none => .step ⟨0, fun _ => (none, 0), none, none⟩ (fun _ => none) (fun _ => 0))

/-- **The output-querying machine.** -/
def oqPTM (M : MultiTapePTM k Bool S (Fin ops)) : MultiTapePTM k Bool (OState S) (Fin (ops + 1)) where
  initial := .inl M.initial
  tr q inp work ans := fun bit => oqTr M q inp work ans bit

/-- The simulation of a configuration of `M`: its output in the last buffer. -/
def embO {x : List Bool} (c : Config k Bool S (Fin ops) x) :
    Config k Bool (OState S) (Fin (ops + 1)) x :=
  ⟨⟨some (toO c.tapes.state), c.tapes.inputPos, c.tapes.workTapes, c.tapes.workTapePos, []⟩,
    liftL ⟨c.tapes.output, [], 0⟩ c.channels⟩

variable {x : List Bool}

theorem embO_step (c : Config k Bool S (Fin ops) x) (a : Turing.Action k Bool S)
    (sy : Fin ops → Option Bool) (mv : Fin ops → SignType) :
    (embO c).step ⟨a.inputTape, a.workTapes, none, some (toO a.state)⟩ (liftL a.output sy)
        (liftL 0 mv) = embO (c.step a sy mv) := by
  refine Config.ext ?_ ?_
  · refine Cfg.ext rfl rfl rfl rfl ?_
    simp [embO, Config.step, Turing.Action.apply]
  · funext o
    refine Fin.lastCases ?_ (fun o => ?_) o
    · simp [embO, Config.step]
    · simp [embO, Config.step]

theorem embO_receive (c : Config k Bool S (Fin ops) x) (o : Fin ops) (nx : S)
    (ans : List Bool) :
    (embO c).receive o.castSucc (.inl nx) ans = embO (c.receive o nx ans) := by
  refine Config.ext ?_ ?_
  · rfl
  · funext o'
    refine Fin.lastCases ?_ (fun o' => ?_) o'
    · have : Fin.last ops ≠ o.castSucc := (Fin.castSucc_lt_last o).ne'
      simp [embO, Config.receive, Function.update_of_ne this]
    · by_cases h : o' = o
      · subst h; simp [embO, Config.receive]
      · have h' : o'.castSucc ≠ o.castSucc := fun e => h (Fin.castSucc_injective _ e)
        simp [embO, Config.receive, Function.update_of_ne h, Function.update_of_ne h']

theorem embO_initial (M : MultiTapePTM k Bool S (Fin ops)) :
    (oqPTM M).initialConfig x = embO (M.initialConfig x) := by
  refine Config.ext rfl ?_
  funext o
  refine Fin.lastCases ?_ (fun o => ?_) o <;> simp [embO, MultiTapeMachine.initialConfig] <;> rfl

end Mach

/-! ### The simulation -/

section Sim

variable {k ops : ℕ} {S : Type} (M : MultiTapePTM k Bool S (Fin ops)) {σ : Type}
  (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) {x : List Bool}

/-- The run law of `M` against the restricted oracle. -/
noncomputable def lawM (n : ℕ) (c : Config k Bool S (Fin ops) x) (s : σ) :
    PMF (Config k Bool S (Fin ops) x × σ) :=
  ProbOracleComp.runWith (fun q => O (q.1.castSucc, q.2)) (M.runOracleConfigFrom n c) s

/-- The run law of the output-querying machine. -/
noncomputable def lawQ (n : ℕ) (c : Config k Bool (OState S) (Fin (ops + 1)) x) (s : σ) :
    PMF (Config k Bool (OState S) (Fin (ops + 1)) x × σ) :=
  ProbOracleComp.runWith O ((oqPTM M).runOracleConfigFrom n c) s

/-- **One step** of the machine from the simulation of a live configuration is one step of `M`. -/
theorem law_step (c : Config k Bool S (Fin ops) x) (hc : c.tapes.state ≠ none) (s : σ) :
    lawQ M O 1 (embO c) s = (lawM M O 1 c s).map fun r => (embO r.1, r.2) := by
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hc
  have hq' : (embO c).tapes.state = some (.inl q) := by simp [embO, hq, toO]
  unfold lawQ lawM
  have h1 := law_succ_live (oqPTM M) O 0 (embO c) s hq'
  have h2 := law_succ_live M (fun q => O (q.1.castSucc, q.2)) 0 c s hq
  simp only [Nat.zero_add] at h1 h2
  rw [h1, h2, PMF.map_bind]
  congr 1
  funext bit
  have hans : (fun o : Fin ops => (embO c).answerSymbols o.castSucc) = c.answerSymbols := by
    funext o
    simp [embO, Config.answerSymbols]
  have htr : (oqPTM M).tr (.inl q) (embO c).tapes.inputSymbol (embO c).tapes.workTapeSymbols
      (embO c).answerSymbols bit =
      redir (M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit) := by
    show redir (M.tr q _ _ (fun o => (embO c).answerSymbols o.castSucc) bit) = _
    rw [hans]
    rfl
  rw [htr]
  cases M.tr q c.tapes.inputSymbol c.tapes.workTapeSymbols c.answerSymbols bit with
  | step a sy mv =>
    simp only [redir, stepLaw]
    rw [embO_step, law_zero, law_zero, PMF.pure_map]
  | query o nx =>
    simp only [redir, stepLaw]
    have hb : ((embO c).channels o.castSucc).queryBuffer = (c.channels o).queryBuffer := by
      simp [embO]
    rw [hb, PMF.map_bind]
    congr 1
    funext r
    rw [embO_receive, law_zero, law_zero, PMF.pure_map]

/-- **The simulation**: if `M` halts within `n` steps and the machine halts within `t` steps
from every exit, `n + t` steps run `M` and then the machine from the exit. -/
theorem law_sim (t : ℕ) : ∀ (n : ℕ) (c : Config k Bool S (Fin ops) x) (s : σ),
    (∀ f ∈ (lawM M O n c s).support, f.1.tapes.state = none) →
    (∀ f ∈ (lawM M O n c s).support, ∀ g ∈ (lawQ M O t (embO f.1) f.2).support,
      g.1.tapes.state = none) →
    lawQ M O (n + t) (embO c) s = (lawM M O n c s).bind fun f => lawQ M O t (embO f.1) f.2 := by
  intro n
  induction n with
  | zero =>
    intro c s _ _
    unfold lawM
    rw [law_zero, PMF.pure_bind, Nat.zero_add]
  | succ n ih =>
    intro c s hhalt hgood
    by_cases hc : c.tapes.state = none
    · unfold lawM at hgood ⊢
      rw [law_halted _ _ _ _ _ hc] at hgood ⊢
      rw [PMF.pure_bind]
      unfold lawQ at hgood ⊢
      rw [show n + 1 + t = t + (n + 1) by omega,
        law_add_of_halted _ _ t (n + 1) (embO c) s (fun g hg => hgood (c, s) (by simp) g hg)]
    · have hsplit : lawM M O (n + 1) c s =
          (lawM M O 1 c s).bind fun r => lawM M O n r.1 r.2 := by
        unfold lawM; rw [show n + 1 = 1 + n by omega, law_add]
      rw [hsplit] at hhalt hgood ⊢
      have hq : lawQ M O (n + 1 + t) (embO c) s =
          (lawQ M O 1 (embO c) s).bind fun r => lawQ M O (n + t) r.1 r.2 := by
        unfold lawQ; rw [show n + 1 + t = 1 + (n + t) by omega, law_add]
      rw [hq, law_step M O c hc s, PMF.bind_map, PMF.bind_bind]
      apply Probability.PMF.bind_congr_on_support
      rintro ⟨c', s'⟩ hc'
      simp only [Function.comp_apply]
      apply ih c' s'
      · intro f hf
        exact hhalt f ((PMF.mem_support_bind_iff _ _ _).mpr ⟨(c', s'), hc', hf⟩)
      · intro f hf
        exact hgood f ((PMF.mem_support_bind_iff _ _ _).mpr ⟨(c', s'), hc', hf⟩)

/-! ### The query and the copy -/

/-- The copy phase after `i` answer bits. -/
def cpy (f : Config k Bool S (Fin ops) x) (r : List Bool) (i : ℕ) :
    Config k Bool (OState S) (Fin (ops + 1)) x :=
  ⟨⟨some (.inr 1), f.tapes.inputPos, f.tapes.workTapes, f.tapes.workTapePos, r.take i⟩,
    liftL ⟨[], r, (i : ℤ)⟩ f.channels⟩

/-- The final configuration. -/
def finO (f : Config k Bool S (Fin ops) x) (r : List Bool) :
    Config k Bool (OState S) (Fin (ops + 1)) x :=
  ⟨⟨none, f.tapes.inputPos, f.tapes.workTapes, f.tapes.workTapePos, r⟩,
    liftL ⟨[], r, (r.length : ℤ)⟩ f.channels⟩

theorem law_copy (f : Config k Bool S (Fin ops) x) (r : List Bool) (s : σ) :
    ∀ d i, i + d = r.length → ∀ e, lawQ M O (d + 1 + e) (cpy f r i) s = PMF.pure (finO f r, s) := by
  intro d
  induction d with
  | zero =>
    intro i hi e
    simp only [Nat.add_zero] at hi
    subst hi
    have hst : (cpy f r r.length).tapes.state = some (.inr 1) := rfl
    unfold lawQ
    rw [show 0 + 1 + e = e + 1 by omega]
    rw [law_succ_det (q := .inr 1) (action := ⟨0, fun _ => (none, 0), none, none⟩)
      (symbol := fun _ => none) (move := fun _ => 0) _ _ _ _ _ hst]
    · rw [law_halted _ _ _ _ _ (by simp [Config.step, Turing.Action.apply])]
      congr 2
      refine Config.ext ?_ ?_
      · refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [cpy, finO, Config.step, Turing.Action.apply]
      · funext o
        refine Fin.lastCases ?_ (fun o => ?_) o <;> simp [cpy, finO, Config.step]
    · intro bit
      have : (cpy f r r.length).answerSymbols (Fin.last ops) = none := by
        simp [cpy, Config.answerSymbols, Channel.answerSymbol]
      simp [oqPTM, oqTr, this]
  | succ d ih =>
    intro i hi e
    have hir : i < r.length := by omega
    have hst : (cpy f r i).tapes.state = some (.inr 1) := rfl
    unfold lawQ at ih ⊢
    rw [show d + 1 + 1 + e = (d + 1 + e) + 1 by omega]
    rw [law_succ_det (q := .inr 1) (action := ⟨0, fun _ => (none, 0), some r[i], some (.inr 1)⟩)
      (symbol := fun _ => none) (move := liftL 1 (fun _ => 0)) _ _ _ _ _ hst]
    · have e1 : (cpy f r i).step ⟨0, fun _ => (none, 0), some r[i], some (.inr 1)⟩
          (fun _ => none) (liftL 1 (fun _ => 0)) = cpy f r (i + 1) := by
        refine Config.ext ?_ ?_
        · refine Cfg.ext ?_ ?_ ?_ ?_ ?_
          · rfl
          · simp [cpy, Config.step, Turing.Action.apply]
          · simp [cpy, Config.step, Turing.Action.apply]
          · simp [cpy, Config.step, Turing.Action.apply]
          · show r.take i ++ (some r[i]).toList = r.take (i + 1)
            rw [List.take_succ_eq_append_getElem hir]
            rfl
        · funext o
          refine Fin.lastCases ?_ (fun o => ?_) o <;> simp [cpy, Config.step]
      rw [e1]
      exact ih (i + 1) (by omega) e
    · intro bit
      have : (cpy f r i).answerSymbols (Fin.last ops) = some r[i] := by
        simp [cpy, Config.answerSymbols, Channel.answerSymbol, hir]
      simp [oqPTM, oqTr, this]

/-- **The exit**: from the simulation of a halted configuration `f`, the machine queries `M`'s
output on the last channel and copies the answer. -/
theorem law_exit (La : ℕ) (f : Config k Bool S (Fin ops) x) (hf : f.tapes.state = none) (s : σ)
    (hL : ∀ r ∈ (O (Fin.last ops, f.tapes.output) s).support, r.1.length ≤ La) :
    lawQ M O (La + 2) (embO f) s =
      (O (Fin.last ops, f.tapes.output) s).map fun r => (finO f r.1, r.2) := by
  have hst : (embO f).tapes.state = some (.inr 0) := by simp [embO, hf, toO]
  unfold lawQ
  rw [show La + 2 = (La + 1) + 1 from rfl, law_succ_live _ _ _ _ _ hst]
  have htr : ∀ bit, (oqPTM M).tr (.inr 0) (embO f).tapes.inputSymbol
      (embO f).tapes.workTapeSymbols (embO f).answerSymbols bit =
      .query (Fin.last ops) (.inr 1) := fun bit => rfl
  simp only [htr, stepLaw]
  rw [PMF.bind_const]
  have hb : ((embO f).channels (Fin.last ops)).queryBuffer = f.tapes.output := by simp [embO]
  rw [hb]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have hrec : (embO f).receive (Fin.last ops) (.inr 1) r.1 = cpy f r.1 0 := by
    refine Config.ext ?_ ?_
    · refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> simp [embO, cpy, Config.receive]
    · funext o
      refine Fin.lastCases ?_ (fun o => ?_) o
      · simp [embO, cpy, Config.receive]
      · have : o.castSucc ≠ Fin.last ops := (Fin.castSucc_lt_last o).ne
        simp [embO, cpy, Config.receive, Function.update_of_ne this]
  rw [hrec]
  have hl := hL r hr
  have := law_copy M O f r.1 r.2 r.1.length 0 (by omega) (La - r.1.length)
  unfold lawQ at this
  rw [show r.1.length + 1 + (La - r.1.length) = La + 1 by omega] at this
  rw [this]
  rfl

end Sim

/-! ### The machine and its law -/

section Pack

variable {ops : ℕ}

/-- **The output-querying machine** of `M`, for answers of at most `La` bits. -/
noncomputable def outQuery (M : Machine ops) (La : ℕ) : Machine (ops + 1) :=
  Machine.ofPTMOps (oqPTM M.machine) (M.time + (La + 2))

/-- The law of the output-querying machine on its final configurations. -/
theorem law_outQuery (M : Machine ops) (La : ℕ) {σ : Type}
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ)
    (hH : Halts M (fun q => O (q.1.castSucc, q.2)) x s)
    (hL : ∀ b s', ∀ r ∈ (O (Fin.last ops, b) s').support, r.1.length ≤ La) :
    lawQ M.machine O (M.time + (La + 2)) ((oqPTM M.machine).initialConfig x) s =
      (lawM M.machine O M.time (M.machine.initialConfig x) s).bind fun f =>
        (O (Fin.last ops, f.1.tapes.output) f.2).map fun r => (finO f.1 r.1, r.2) := by
  rw [embO_initial]
  have hex : ∀ f ∈ (lawM M.machine O M.time (M.machine.initialConfig x) s).support,
      lawQ M.machine O (La + 2) (embO f.1) f.2 =
        (O (Fin.last ops, f.1.tapes.output) f.2).map fun r => (finO f.1 r.1, r.2) :=
    fun f hf => law_exit M.machine O La f.1 (hH f hf) f.2 (hL _ _)
  rw [law_sim M.machine O (La + 2) M.time _ s hH (fun f hf g hg => by
    rw [hex f hf, PMF.mem_support_map_iff] at hg
    obtain ⟨r, _, rfl⟩ := hg
    rfl)]
  exact Probability.PMF.bind_congr_on_support _ _ _ hex

/-- **The law of the output-querying machine.** -/
theorem runWith_outQuery (M : Machine ops) (La : ℕ) {σ : Type}
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ)
    (hH : Halts M (fun q => O (q.1.castSucc, q.2)) x s)
    (hL : ∀ b s', ∀ r ∈ (O (Fin.last ops, b) s').support, r.1.length ≤ La) :
    (outQuery M La).runWith O x s =
      (M.runWith (fun q => O (q.1.castSucc, q.2)) x s).bind fun r => O (Fin.last ops, r.1) r.2 := by
  rw [outQuery, Machine.runWith_ofPTMOps, MultiTapePTM.runOracle_eq_map,
    ProbOracleComp.runWith_map]
  have h := law_outQuery M La O x s hH hL
  unfold lawQ at h
  rw [h, runWith_eq_map, PMF.map_bind, PMF.bind_map]
  unfold lawM
  congr 1
  funext f
  rw [PMF.map_comp]
  simp only [Function.comp_def, finO]
  exact PMF.map_id _

/-- **The output-querying machine halts.** -/
theorem halts_outQuery (M : Machine ops) (La : ℕ) {σ : Type}
    (O : Fin (ops + 1) × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s : σ)
    (hH : Halts M (fun q => O (q.1.castSucc, q.2)) x s)
    (hL : ∀ b s', ∀ r ∈ (O (Fin.last ops, b) s').support, r.1.length ≤ La) :
    Halts (outQuery M La) O x s := by
  refine halts_ofPTMOps _ _ O x s fun g hg => ?_
  have h := law_outQuery M La O x s hH hL
  unfold lawQ at h
  rw [h, PMF.mem_support_bind_iff] at hg
  obtain ⟨f, _, hg⟩ := hg
  rw [PMF.mem_support_map_iff] at hg
  obtain ⟨r, _, rfl⟩ := hg
  rfl

/-! ### Cost -/

theorem size_add_two_le (n : ℕ) : Nat.size (n + 2) ≤ Nat.size n + 2 := by
  have h1 := InSubmit.size_succ_le (n + 1)
  have h2 := InSubmit.size_succ_le n
  show Nat.size (n + 1 + 1) ≤ _
  omega

/-- **The cost of the output-querying machine**: at most `(La + 29) · cost M`. -/
theorem cost_outQuery_le (M : Machine ops) (La : ℕ) :
    (outQuery M La).cost ≤ (La + 29) * M.cost := by
  have hs : 1 ≤ M.states := Fin.pos M.machine.initial
  have hd : (outQuery M La).descLen = 6 * (M.states + 2) * 3 ^ M.tapes * 3 ^ (ops + 1) *
      Machine.entryBits M.tapes (M.states + 2) (ops + 1) := by
    rw [outQuery, Machine.descLen_ofPTMOps]
    simp [Fintype.card_sum, Fintype.card_fin]
  have hA : M.descLen = 6 * M.states * 3 ^ M.tapes * 3 ^ ops *
      Machine.entryBits M.tapes M.states ops := rfl
  have he : Machine.entryBits M.tapes (M.states + 2) (ops + 1) ≤
      3 * Machine.entryBits M.tapes M.states ops := by
    have := size_add_two_le M.states
    have := InSubmit.size_succ_le ops
    simp only [Machine.entryBits]
    omega
  have hdl : (outQuery M La).descLen ≤ 27 * M.descLen := by
    rw [hd, hA]
    calc 6 * (M.states + 2) * 3 ^ M.tapes * 3 ^ (ops + 1) *
          Machine.entryBits M.tapes (M.states + 2) (ops + 1)
        ≤ 6 * (3 * M.states) * 3 ^ M.tapes * 3 ^ (ops + 1) *
          (3 * Machine.entryBits M.tapes M.states ops) := by gcongr; omega
      _ = 27 * (6 * M.states * 3 ^ M.tapes * 3 ^ ops * Machine.entryBits M.tapes M.states ops) := by
          ring
  have ht : (outQuery M La).time = M.time + (La + 2) := rfl
  have h1 := M.one_le_cost
  unfold Machine.cost at h1 ⊢
  rw [ht]
  nlinarith

end Pack

end Foundations.OutQ
