import Definitions.Def_Foundations_CTR_RedProgs

/-!
# The handler routine of the counter-mode reduction (Theorem 5.3) as a composition of phases

The PRF adversary `B_b` of `Foundations.CTR.reduction_exists` answers each query `(m₀, m₁)` of the
CPA adversary `A` by one forwarding routine on the layout of the EtM reductions
(`Def_Foundations_EtM_RedCore`, with a trivial machine block `Mc0`):

1. `takePhase`: the first `Lq + 1` bits `C` of the query onto view `39`;
2. stage A of the EtM reduction (`EtMR.stA`, no padding): parse `C` as a pair of messages of equal
   valid lengths; on success flag view `29` and write `frame C` on view `36`;
3. branch on the flag; if raised:
   * stage B (`stB`): parse the pair, keep `m_b`, draw `x ←R {0,1}^n` (fair coins);
   * `ℓ` **rounds** (`repM`): if the remaining message is not blank, query the host's channel at
     the counter `x + j` (`prepP`, `queryPhase`) and append the answer to the pad, drop `m` bits of
     the remaining message and increment the counter (`postP`);
   * the answer `encodeTuple [x, m_b ⊕ pad]` (`finP`);
   otherwise the empty answer.

`repM r z k` is the machine `r` repeated `k` times, then `z` (a generic unrolled repetition of
phases on stores, `SRuns.rep`, with an invariant kept by each round).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

namespace Foundations.CTRR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.CTR

/-! ### Unrolled repetition of a phase on stores -/

section Rep

variable {nn : ℕ} {Op : Type} [DecidableEq Op]

/-- The states of `k` rounds then the final machine. -/
def RepS (S S0 : Type) : ℕ → Type
  | 0 => S0
  | k + 1 => S ⊕ RepS S S0 k

theorem finite_RepS (S S0 : Type) [Finite S] [Finite S0] : ∀ k, Finite (RepS S S0 k)
  | 0 => inferInstanceAs (Finite S0)
  | k + 1 => by
    haveI := finite_RepS S S0 k
    exact inferInstanceAs (Finite (S ⊕ RepS S S0 k))

instance instFiniteRepS (S S0 : Type) [Finite S] [Finite S0] (k : ℕ) : Finite (RepS S S0 k) :=
  finite_RepS S S0 k

/-- **`r` repeated `k` times, then `z`.** -/
def repM {S S0 : Type} (r : MultiTapePTM nn Bool S Op) (z : MultiTapePTM nn Bool S0 Op) :
    (k : ℕ) → MultiTapePTM nn Bool (RepS S S0 k) Op
  | 0 => z
  | k + 1 => r.seq (repM r z k)

/-- The program of `k` rounds then the final program. -/
def repF (F G : (Fin nn → List Bool) → ProbOracleComp (fun _ : Op × List Bool => List Bool)
    (Fin nn → List Bool)) : ℕ → (Fin nn → List Bool) →
    ProbOracleComp (fun _ : Op × List Bool => List Bool) (Fin nn → List Bool)
  | 0 => G
  | k + 1 => fun s => F s >>= repF F G k

/-- **Unrolled repetition**: if each round keeps the invariant `P`, `k` rounds then `z` run
within `k · t + t₀` steps. -/
theorem SRuns.rep {S S0 : Type} {r : MultiTapePTM nn Bool S Op} {z : MultiTapePTM nn Bool S0 Op}
    {t t₀ : ℕ} {P : (Fin nn → List Bool) → Prop} {F G}
    (hr : SRuns r t P F) (hz : SRuns z t₀ P G) (hP : ∀ s, P s → ∀ a, Supp (F s) a → P a) :
    ∀ k, SRuns (repM r z k) (k * t + t₀) P (repF F G k)
  | 0 => by
    show SRuns z (0 * t + t₀) P G
    rw [Nat.zero_mul, Nat.zero_add]; exact hz
  | k + 1 => by
    have h := hr.seq (SRuns.rep hr hz hP k) hP
    have e : (k + 1) * t + t₀ = t + (k * t + t₀) := by ring
    rw [e]
    exact h

end Rep

/-! ### The parameters and the phases -/

/-- The machine block of the layout (never run). -/
noncomputable def Mc0 : Machine := Prog.toMachineT (Prog.nop (0 : Fin 1)) 0 0 0

section Params

variable (p : Cipher.Params) (b : Bool) (n m ℓ : ℕ)

/-- The bound of the variable-length words of the programs. -/
def Nc : ℕ := Lq p.msgLens + n + m + 3

/-- The bound of the view tapes. -/
def Nf : ℕ := 4 * Nc p n m + 8

/-- The bound function of the view phases. -/
def ℓg : Fin 42 → ℕ := fun _ => Nf p n m

/-- The phases. -/
noncomputable def mT := takePhase (Op := Fin 1) (Lq p.msgLens) (eT Mc0)
noncomputable def mA := liftOps (ops' := 1) (viewPhase Mc0 (stA (Nc p n m) (Lq p.msgLens) 0 (lsE p)))
noncomputable def mB := liftOps (ops' := 1) (viewPhase Mc0 (stB b n (Nc p n m)))
noncomputable def mP := liftOps (ops' := 1) (viewPhase Mc0 (prepP n m (Nc p n m)))
noncomputable def mQ := queryPhase (0 : Fin 1) (eQ Mc0)
noncomputable def mPo := liftOps (ops' := 1) (viewPhase Mc0 (postP m))
noncomputable def mN := liftOps (ops' := 1) (viewPhase Mc0 (Prog.nop (2 : Fin 42)))
noncomputable def mF := liftOps (ops' := 1) (viewPhase Mc0 (finP (Nc p n m)))

/-- **One round**: prepare; if a query was prepared, query and append; otherwise nothing. -/
noncomputable def roundM :=
  (mP p n m).seq (MultiTapePTM.branch (eW Mc0 28) (mQ.seq (mPo m)) mN)

/-- **The handler routine** of `B_b`. -/
noncomputable def mainM :=
  ((mT p).seq (mA p n m)).seq (MultiTapePTM.branch (eW Mc0 29)
    (((mB p b n m).seq (repM (roundM p n m) mN ℓ)).seq (mF p n m)) mN)

end Params

/-! ### The invariant of the rounds -/

section Inv

variable (p : Cipher.Params) (n m : ℕ)

/-- The invariant of the round views: the message is short, the IV has `n` bits, the remaining
message is a whole number of blocks, and the pad and the remaining message together are at most
as long as the message. -/
def InvR (msg rem x pad : List Bool) : Prop :=
  msg.length ≤ maxL p.msgLens ∧ x.length = n ∧ (∃ r, rem.length = r * m) ∧
    pad.length + rem.length ≤ msg.length

/-- Before a round. -/
def PR (s : Fin (nT Mc0) → List Bool) : Prop :=
  ∃ q msg rem x j pad, InvR p n m msg rem x pad ∧ s = G Mc0 q (VR n msg rem x j pad)

/-- Before the query. -/
def PQ (s : Fin (nT Mc0) → List Bool) : Prop :=
  ∃ q msg rem x j pad, InvR p n m msg rem x pad ∧ rem ≠ [] ∧
    s = G Mc0 q (VP n m msg rem x j pad)

/-- Before the end of the round. -/
def PPo (s : Fin (nT Mc0) → List Bool) : Prop :=
  ∃ q msg rem x j pad a, InvR p n m msg rem x pad ∧ rem ≠ [] ∧ a.length ≤ m ∧
    s = G Mc0 q (Function.update (VP n m msg rem x j pad) 37 a)

theorem Nc_ge : Lq p.msgLens + n + m + 3 ≤ Nc p n m := le_rfl

theorem maxL_le_Lq : maxL p.msgLens ≤ Lq p.msgLens := by unfold Lq; omega

theorem fits_VR {msg rem x pad : List Bool} (j : ℕ) (h : InvR p n m msg rem x pad) :
    Fits (VR n msg rem x j pad) (ℓg p n m) := by
  obtain ⟨h1, h2, -, h4⟩ := h
  have := maxL_le_Lq p
  have hc := Nc_ge p n m
  intro i
  simp only [ℓg, Nf]
  rw [VR_apply]
  split_ifs <;> (try simp [length_ctrW, oneW]) <;> omega

theorem fits_VP {msg rem x pad : List Bool} (j : ℕ) (h : InvR p n m msg rem x pad) :
    Fits (VP n m msg rem x j pad) (ℓg p n m) := by
  have hc := Nc_ge p n m
  refine fits_upd (fits_upd (fits_VR p n m j h) 36 ?_) 28 (by simp [ℓg, Nf])
  simp [ℓg, Nf, length_ctrW]; omega

theorem fits_VQ {msg rem x pad a : List Bool} (j : ℕ) (h : InvR p n m msg rem x pad)
    (ha : a.length ≤ m) : Fits (Function.update (VP n m msg rem x j pad) 37 a) (ℓg p n m) := by
  have hc := Nc_ge p n m
  exact fits_upd (fits_VP p n m j h) 37 (by simp [ℓg, Nf]; omega)

theorem invR_post {msg rem x pad a : List Bool} (h : InvR p n m msg rem x pad) (hrem : rem ≠ [])
    : InvR p n m msg (rem.drop m) x (pad ++ a.take m) := by
  obtain ⟨h1, h2, ⟨r, hr⟩, h4⟩ := h
  have hr1 : 1 ≤ r := by
    rcases r with _ | r
    · simp at hr; exact absurd hr hrem
    · omega
  have hmr : m ≤ rem.length := by rw [hr]; nlinarith
  refine ⟨h1, h2, ⟨r - 1, ?_⟩, ?_⟩
  · rw [List.length_drop, hr, Nat.sub_mul, one_mul]
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

end Inv

/-! ### The specification of a round -/

section Round

variable (p : Cipher.Params) (n m : ℕ)

/-- The program of a view phase. -/
noncomputable def vF (P : Prog 42) (s : Fin (nT Mc0) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT Mc0) → List Bool) :=
  ProbOracleComp.sample ((embedF (eW Mc0) s) <$> Prog.denote P (fun i => s (eW Mc0 i)))

/-- The query of a round: the counter (view `33`) reversed. -/
noncomputable def Qc (s : Fin (nT Mc0) → List Bool) : List Bool := (s (eW Mc0 33)).reverse

/-- The program of the query phase. -/
noncomputable def qF (s : Fin (nT Mc0) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT Mc0) → List Bool) :=
  (fun w => Function.update s (eQ Mc0 tOut) (w.take m)) <$> ProbOracleComp.query ((0 : Fin 1), Qc s)

/-- The clocks. -/
noncomputable def tP : ℕ := Prog.timeBoundT (prepP n m (Nc p n m)) (ℓg p n m)
noncomputable def tN : ℕ := Prog.timeBoundT (Prog.nop (2 : Fin 42)) (ℓg p n m)
noncomputable def tQP : ℕ := queryTime n m + Prog.timeBoundT (postP m) (ℓg p n m)
noncomputable def tR : ℕ := tP p n m + (tQP p n m + tN p n m + 1)

/-- The program of a round. -/
noncomputable def roundF (s : Fin (nT Mc0) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT Mc0) → List Bool) :=
  vF (prepP n m (Nc p n m)) s >>= fun s' =>
    if s' (eW Mc0 28) = [] then vF (Prog.nop (2 : Fin 42)) s' else qF m s' >>= vF (postP m)

theorem srP : SRuns (mP p n m) (tP p n m) (PR p n m) (vF (prepP n m (Nc p n m))) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_prepP n m _)) (ℓg p n m)).lift).mono le_rfl
    fun s ⟨q, msg, rem, x, j, pad, hI, hs⟩ => by subst hs; rw [G_comp]; exact fits_VR p n m j hI

theorem srN : SRuns mN (tN p n m) (PR p n m) (vF (Prog.nop (2 : Fin 42))) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_nop' _)) (ℓg p n m)).lift).mono le_rfl
    fun s ⟨q, msg, rem, x, j, pad, hI, hs⟩ => by subst hs; rw [G_comp]; exact fits_VR p n m j hI

theorem srQ : SRuns mQ (queryTime n m) (PQ p n m) (qF m) :=
  (srunsQuery (0 : Fin 1) (eQ Mc0) m n Qc).mono le_rfl
    fun s ⟨q, msg, rem, x, j, pad, hI, hrem, hs⟩ => by
      subst hs
      have h33 : Qc (G Mc0 q (VP n m msg rem x j pad)) = ctrW n x j := by
        simp [Qc, VP, VR_apply]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [eQ_in, G_eW, h33]; simp [VP]
      · rw [h33, length_ctrW]
      · rw [eQ_out, G_eW]; simp [VP, VR_apply]
      · rw [eQ_2, G_eW]; simp [VP, VR_apply]

theorem srPo : SRuns (mPo m) (Prog.timeBoundT (postP m) (ℓg p n m)) (PPo p n m) (vF (postP m)) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_postP m)) (ℓg p n m)).lift).mono le_rfl
    fun s ⟨q, msg, rem, x, j, pad, a, hI, _, ha, hs⟩ => by
      subst hs; rw [G_comp]; exact fits_VQ p n m j hI ha

theorem tQ {s a : Fin (nT Mc0) → List Bool} (hs : PQ p n m s) (ha : Supp (qF m s) a) :
    PPo p n m a := by
  obtain ⟨q, msg, rem, x, j, pad, hI, hrem, rfl⟩ := hs
  obtain ⟨w, -, rfl⟩ := supp_map ha
  rw [eQ_out, update_G]
  exact ⟨q, msg, rem, x, j, pad, w.take m, hI, hrem, List.length_take_le _ _, rfl⟩

theorem tPo {s a : Fin (nT Mc0) → List Bool} (hs : PPo p n m s) (ha : Supp (vF (postP m) s) a) :
    PR p n m a := by
  obtain ⟨q, msg, rem, x, j, pad, w, hI, hrem, hw, rfl⟩ := hs
  rw [supp_view _ (cf_postP m) ha, run_postP]
  exact ⟨q, msg, rem.drop m, x, j + 1, pad ++ w.take m, invR_post p n m hI hrem, rfl⟩

theorem tNop {s a : Fin (nT Mc0) → List Bool} (hs : PR p n m s)
    (ha : Supp (vF (Prog.nop (2 : Fin 42)) s) a) : PR p n m a := by
  obtain ⟨q, msg, rem, x, j, pad, hI, rfl⟩ := hs
  rw [supp_view _ (cf_nop' _) ha, run_nop]
  exact ⟨q, msg, rem, x, j, pad, hI, rfl⟩

theorem tPrep {s a : Fin (nT Mc0) → List Bool} (hs : PR p n m s)
    (ha : Supp (vF (prepP n m (Nc p n m)) s) a) :
    (a (eW Mc0 28) ≠ [] → PQ p n m a) ∧ (a (eW Mc0 28) = [] → PR p n m a) := by
  obtain ⟨q, msg, rem, x, j, pad, hI, rfl⟩ := hs
  rw [supp_view _ (cf_prepP n m _) ha]
  have hc := Nc_ge p n m
  by_cases hrem : rem = []
  · subst hrem
    rw [run_prepP_nil]
    exact ⟨fun h => absurd (by simp [VR_apply]) h, fun _ => ⟨q, msg, [], x, j, pad, hI, rfl⟩⟩
  · rw [run_prepP_cons n m _ msg rem x j pad hrem (by omega)]
    exact ⟨fun _ => ⟨q, msg, rem, x, j, pad, hI, hrem, rfl⟩, fun h => absurd h (by simp [VP])⟩

/-- **One round keeps the invariant.** -/
theorem srRound : SRuns (roundM p n m) (tR p n m) (PR p n m) (roundF p n m) := by
  have hQP := (srQ p n m).seq (srPo p n m) fun s hs a ha => tQ p n m hs ha
  have hBr := SRuns.branch (eW Mc0 28) (hQP.mono (t' := tQP p n m + tN p n m)
      (by unfold tQP; omega) fun s h => h)
    ((srN p n m).mono (t' := tQP p n m + tN p n m) (by omega) fun s h => h)
  exact (srP p n m).seq hBr fun s hs a ha => tPrep p n m hs ha

theorem supp_round {s a : Fin (nT Mc0) → List Bool} (hs : PR p n m s)
    (ha : Supp (roundF p n m s) a) : PR p n m a := by
  obtain ⟨a', h1, h2⟩ := supp_bind ha
  have hp := tPrep p n m hs h1
  by_cases h28 : a' (eW Mc0 28) = []
  · rw [if_pos h28] at h2
    exact tNop p n m (hp.2 h28) h2
  · rw [if_neg h28] at h2
    obtain ⟨a'', h3, h4⟩ := supp_bind h2
    exact tPo p n m (tQ p n m (hp.1 h28) h3) h4

/-- **`k` rounds then nothing.** -/
theorem srRounds (k : ℕ) :
    SRuns (repM (roundM p n m) mN k) (k * tR p n m + tN p n m) (PR p n m)
      (repF (roundF p n m) (vF (Prog.nop (2 : Fin 42))) k) :=
  SRuns.rep (srRound p n m) (srN p n m) (fun s hs a ha => supp_round p n m hs ha) k

end Round

/-! ### Valid queries -/

section Valid

variable (p : Cipher.Params)

theorem lorPair_isSome (b : Bool) (q : List Bool) :
    (CPACipher.lorPair p b q).isSome = (CPACipher.lorPair p false q).isSome := by
  unfold CPACipher.lorPair
  rcases decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨_, _⟩⟩⟩⟩ <;> simp
  split_ifs <;> simp

theorem lorPair_some {b : Bool} {q msg : List Bool} (h : CPACipher.lorPair p b q = some msg) :
    ∃ m₀ m₁, q = encodeTuple [m₀, m₁] ∧ Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧
      msg = (if b then m₁ else m₀) := by
  unfold CPACipher.lorPair at h
  rcases hq : decodeArgs 2 q with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨_, _⟩⟩⟩⟩ <;> rw [hq] at h <;>
    simp only [reduceCtorEq] at h
  by_cases hm : Cipher.IsMsg p m₀ ∧ Cipher.IsMsg p m₁ ∧ m₀.length = m₁.length
  · rw [if_pos hm] at h
    exact ⟨m₀, m₁, (EtM.decodeArgs_some hq).2.symm, hm.1, hm.2.1, (Option.some.inj h).symm⟩
  · rw [if_neg hm] at h; cases h

theorem lorPair_none {b : Bool} {q : List Bool} (h : CPACipher.lorPair p b q = none) :
    (CPACipher.lorPair p false q).isSome = false := by
  rw [← lorPair_isSome p b q, h]; rfl

end Valid

/-! ### The specification of the handler routine -/

section Main

variable (p : Cipher.Params) (b : Bool) (n m ℓ : ℕ)

/-- After the prefix phase. -/
def W1 (q : List Bool) : Fin 42 → List Bool :=
  Function.update (lv [] [true]) 39 (q.take (Lq p.msgLens + 1))

/-- After stage A. -/
noncomputable def W2 (q : List Bool) : Fin 42 → List Bool :=
  vA (Lq p.msgLens) 0 p.msgLens [true] (q.take (Lq p.msgLens + 1))

/-- The predicates of the phases. -/
def P0 (s : Fin (nT Mc0) → List Bool) : Prop := ∃ q, s = G Mc0 q (lv [] [true])
def P1 (s : Fin (nT Mc0) → List Bool) : Prop := ∃ q, s = G Mc0 q (W1 p q)
noncomputable def PB (s : Fin (nT Mc0) → List Bool) : Prop :=
  ∃ q, (CPACipher.lorPair p false q).isSome = true ∧ s = G Mc0 q (W2 p q)
noncomputable def PZ (s : Fin (nT Mc0) → List Bool) : Prop :=
  ∃ q, (CPACipher.lorPair p false q).isSome = false ∧ s = G Mc0 q (W2 p q)

theorem gA_W (q : List Bool) :
    gA (Lq p.msgLens) p.msgLens [true] (q.take (Lq p.msgLens + 1)) =
      (CPACipher.lorPair p false q).isSome := by
  rw [gA_eq p q _ _ (maxL_le_Lq p)]; simp

theorem W2_29 (q : List Bool) : W2 p q 29 = EtMM.flagW (CPACipher.lorPair p false q).isSome := by
  simp [W2, vA, gA_W]

theorem W2_false (q : List Bool) (h : (CPACipher.lorPair p false q).isSome = false) :
    W2 p q = lv [] [true] := by
  funext i
  simp only [W2, vA, gA_W, h, lv]
  by_cases h1 : i = 1
  · subst h1; simp
  · by_cases h2 : i = 2
    · subst h2; simp
    · simp [h1, h2, EtMM.flagW]

theorem fits_W1 (q : List Bool) : Fits (W1 p q) (ℓg p n m) := by
  have hc := Nc_ge p n m
  refine fits_upd (fits_lv (by simp) (by simp [ℓg, Nf] <;> omega)) 39 ?_
  show _ ≤ Nf p n m
  rw [List.length_take]; unfold Nf; omega

theorem fits_W2 (q : List Bool) : Fits (W2 p q) (ℓg p n m) := by
  have hc := Nc_ge p n m
  refine fits_vA (show _ ≤ Nf p n m by simp [Nf] <;> omega)
    (show _ ≤ Nf p n m by rw [List.length_take]; unfold Nf; omega)

theorem run_W1 (q : List Bool) :
    run (stA (Nc p n m) (Lq p.msgLens) 0 (lsE p)) (W1 p q) = W2 p q := by
  have hc := Nc_ge p n m
  exact run_stA _ _ _ p.msgLens _ _ (by rw [List.length_take]; omega)

/-- The clocks. -/
noncomputable def tB : ℕ := Prog.timeBoundT (stB b n (Nc p n m)) (ℓg p n m)
noncomputable def tF : ℕ := Prog.timeBoundT (finP (Nc p n m)) (ℓg p n m)
noncomputable def tY : ℕ := tB p b n m + (ℓ * tR p n m + tN p n m) + tF p n m + tN p n m

/-- **The clock of the handler routine.** -/
noncomputable def tMain : ℕ := takeTime (Lq p.msgLens) +
  Prog.timeBoundT (stA (Nc p n m) (Lq p.msgLens) 0 (lsE p)) (ℓg p n m) + (tY p b n m ℓ + 1)

/-- **The program of the handler routine.** -/
noncomputable def mainF (s : Fin (nT Mc0) → List Bool) :
    ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT Mc0) → List Bool) :=
  (pure (Function.update s (eT Mc0 tOut) ((s (eT Mc0 tIn)).take (Lq p.msgLens + 1))) >>=
    vF (stA (Nc p n m) (Lq p.msgLens) 0 (lsE p))) >>= fun s' =>
  if s' (eW Mc0 29) = [] then vF (Prog.nop (2 : Fin 42)) s'
  else (vF (stB b n (Nc p n m)) s' >>= repF (roundF p n m) (vF (Prog.nop (2 : Fin 42))) ℓ) >>=
    vF (finP (Nc p n m))

theorem srT : SRuns (mT p) (takeTime (Lq p.msgLens)) P0
    (fun s => pure (Function.update s (eT Mc0 tOut)
      ((s (eT Mc0 tIn)).take (Lq p.msgLens + 1)))) :=
  (srunsTake (Op := Fin 1) _ _).mono le_rfl fun s ⟨q, hs⟩ => by
    subst hs; rw [eT_out, eT_2]; simp [lv]

theorem srA : SRuns (mA p n m) (Prog.timeBoundT (stA (Nc p n m) (Lq p.msgLens) 0 (lsE p))
    (ℓg p n m)) (P1 p) (vF (stA (Nc p n m) (Lq p.msgLens) 0 (lsE p))) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_stA _ _ _ _)) (ℓg p n m)).lift).mono le_rfl
    fun s ⟨q, hs⟩ => by subst hs; rw [G_comp]; exact fits_W1 p n m q

theorem srB : SRuns (mB p b n m) (tB p b n m) (PB p) (vF (stB b n (Nc p n m))) :=
  ((srunsView Mc0 _ (wf_stB b n _) (ℓg p n m)).lift).mono le_rfl
    fun s ⟨q, _, hs⟩ => by subst hs; rw [G_comp]; exact fits_W2 p n m q

theorem srZ : SRuns mN (tN p n m) (PZ p) (vF (Prog.nop (2 : Fin 42))) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_nop' _)) (ℓg p n m)).lift).mono le_rfl
    fun s ⟨q, _, hs⟩ => by subst hs; rw [G_comp]; exact fits_W2 p n m q

theorem srF : SRuns (mF p n m) (tF p n m) (PR p n m) (vF (finP (Nc p n m))) :=
  ((srunsView Mc0 _ (wf_of_lf _ (lf_finP _)) (ℓg p n m)).lift).mono le_rfl
    fun s ⟨q, msg, rem, x, j, pad, hI, hs⟩ => by subst hs; rw [G_comp]; exact fits_VR p n m j hI

theorem tT {s a : Fin (nT Mc0) → List Bool} (hs : P0 s)
    (ha : Supp (Op := Fin 1) (pure (Function.update s (eT Mc0 tOut)
      ((s (eT Mc0 tIn)).take (Lq p.msgLens + 1)))) a) : P1 p a := by
  obtain ⟨q, rfl⟩ := hs
  rw [supp_pure ha, eT_out, eT_in, G_zero, update_G]
  exact ⟨q, rfl⟩

theorem tA {s a : Fin (nT Mc0) → List Bool} (hs : P1 p s)
    (ha : Supp (vF (stA (Nc p n m) (Lq p.msgLens) 0 (lsE p)) s) a) :
    (a (eW Mc0 29) ≠ [] → PB p a) ∧ (a (eW Mc0 29) = [] → PZ p a) := by
  obtain ⟨q, rfl⟩ := hs
  rw [supp_view _ (cf_stA _ _ _ _) ha, run_W1, G_eW, W2_29]
  refine ⟨fun h => ⟨q, ?_, rfl⟩, fun h => ⟨q, ?_, rfl⟩⟩
  · by_contra hc; simp only [Bool.not_eq_true] at hc; rw [hc] at h; exact h rfl
  · by_contra hc; simp only [Bool.not_eq_false] at hc; rw [hc] at h; simp [EtMM.flagW] at h

/-- The view after stage B. -/
theorem law_W2 (q : List Bool) (msg : List Bool) (h : CPACipher.lorPair p b q = some msg) :
    Prog.law (stB b n (Nc p n m)) (W2 p q) = (uniformWord n).map fun x => VR n msg msg x 0 [] := by
  obtain ⟨m₀, m₁, hq, h0, h1, rfl⟩ := lorPair_some p h
  have hv : (CPACipher.lorPair p false q).isSome = true := by
    rw [← lorPair_isSome p b q, h]; rfl
  have hc := Nc_ge p n m
  have hL := maxL_le_Lq p
  have hqL : q.length ≤ Lq p.msgLens := by
    rw [hq, len_pair]; have := le_maxL _ h0; have := le_maxL _ h1; unfold Lq; omega
  have htake : q.take (Lq p.msgLens + 1) = q := take_eq_of_valid p q hv
  have h0' := le_maxL _ h0
  have h1' := le_maxL _ h1
  refine law_stB n (Nc p n m) b (W2 p q) m₀ m₁ ?_ ?_ ?_ (by rw [← hq]; omega) (by omega)
    (by omega)
  · have hg := gA_W p q
    rw [hv, htake] at hg
    simp [W2, vA, hg, htake, ← hq]
  · intro i a c d; simp [W2, vA, a, c, d]
  · simp [W2, vA]

theorem tB' (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks m msg * m = msg.length)
    {s a : Fin (nT Mc0) → List Bool} (hs : PB p s)
    (ha : Supp (vF (stB b n (Nc p n m)) s) a) : PR p n m a := by
  obtain ⟨q, hv, rfl⟩ := hs
  have hS := supp_sample ha
  rw [eval_view] at hS
  rcases hl : CPACipher.lorPair p b q with _ | msg
  · rw [← lorPair_isSome p b q, hl] at hv; cases hv
  rw [law_W2 p b n m q msg hl, PMF.map_comp, PMF.mem_support_map_iff] at hS
  obtain ⟨x, hx, rfl⟩ := hS
  obtain ⟨m₀, m₁, -, h0, h1, hmb⟩ := lorPair_some p hl
  have hmM : Cipher.IsMsg p msg := by rw [hmb]; cases b <;> assumption
  refine ⟨q, msg, msg, x, 0, [], ⟨?_, BitString.length_of_mem_support_uniformList hx,
    ⟨blocks m msg, (hmsg msg hmM).symm⟩, by simp⟩, rfl⟩
  exact le_maxL _ hmM

/-- **The specification of the handler routine.** -/
theorem sruns_main (hmsg : ∀ msg, Cipher.IsMsg p msg → blocks m msg * m = msg.length) :
    SRuns (mainM p b n m ℓ) (tMain p b n m ℓ) P0 (mainF p b n m ℓ) := by
  have hBR := (srB p b n m).seq (srRounds p n m ℓ) fun s hs a ha => tB' p b n m hmsg hs ha
  have hY := hBR.seq (srF p n m) fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    have hR : ∀ k s, PR p n m s → ∀ a,
        Supp (repF (roundF p n m) (vF (Prog.nop (2 : Fin 42))) k s) a → PR p n m a := by
      intro k
      induction k with
      | zero => intro s hs a ha; exact tNop p n m hs ha
      | succ k ih =>
        intro s hs a ha
        obtain ⟨a', h1, h2⟩ := supp_bind ha
        exact ih a' (supp_round p n m hs h1) a h2
    exact hR ℓ a' (tB' p b n m hmsg hs h1) a h2
  have hBr := SRuns.branch (eW Mc0 29) (hY.mono (t' := tY p b n m ℓ) (by unfold tY; omega)
      fun s h => h)
    ((srZ p n m).mono (t' := tY p b n m ℓ) (by unfold tY; omega) fun s h => h)
  have hTA := (srT p).seq (srA p n m) fun s hs a ha => tT p hs ha
  have hAll := hTA.seq hBr fun s hs a ha => by
    obtain ⟨a', h1, h2⟩ := supp_bind ha
    exact tA p n m (tT p hs h1) h2
  exact hAll

end Main

end Foundations.CTRR
