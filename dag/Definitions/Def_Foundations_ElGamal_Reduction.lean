import Definitions.Def_Foundations_Impl_ElGamal
import Definitions.Def_Foundations_InlineForward
import Definitions.Def_Foundations_StreamCipher_Reduction

/-!
# The three wrappers of Theorem 11.5 (ElGamal) as explicit machines, from kits

Boneh–Shoup (v0.6), Section 11.5.2 (p. 448–451), proof of Theorem 11.5: from a semantic-security
adversary `A` against ElGamal the proof builds a DDH adversary `B_ddh`, a KDF adversary `B_kdf` and
a cipher adversary `B_s` (`Def_Foundations_Impl_ElGamal`: `DDHLaw`, `KDFLaw`, `SSLaw`,
`Reductions`). This file builds the three machines from `A` and proves their laws and a cost
`≤ C · X^d · cost A` (`X = ElGamal.sizeX`), **from kits** (structures with a specification):

* `FetchKit` (generic): a machine transformer `F N : Machine 1 → Machine 2` such that `F N A`
  first queries its **new** channel `1` with the empty word and then runs `A` **on the answer**
  (of at most `N` bits), `A`'s channel being channel `0` (`FetchKit.law`), with
  `cost ≤ c (N + 1) cost A`. It lets the inlining kits (which run `A` on a fixed word, or on the
  reduction's own input) give `A` an input computed at run time (here the public key `g^α`).
* `EncHandlerKit`: the handler routines (two channels) of the closed challenger `encOracle b`:
  channel `1` answers `A`'s input `a` from the state; channel `0` answers the first well-formed
  query `(m₀, m₁)` with `encodeTuple [v, c]`, `c ← E_s(k, m_b)`, the state holding `(a, v, k)`.
* `FwdHandlerKit`: the forwarding routines (`Def_Foundations_InlineRelay`, `FwdRoutine`) of the
  joint oracle `fwdOracle`: channel `1` samples `α, β ← D` and answers `view (g^α)`; channel `0`
  forwards the first well-formed query to the host's challenger and answers `encodeTuple [g^β, c]`.
* `PreDDHKit`: a machine mapping `g^α ‖ g^β ‖ g^γ` to the state word
  `encodeTuple [view (g^α), g^β, k]` with `k ← H(g^β, g^γ)`.
* `PreKDFKit`: a machine mapping `encodeTuple [pw_K, g^β, z]` to
  `encodeTuple [view (g^α), g^β, z]`, `α ← D`.
* The post-processor of the stream-cipher reduction (`StreamCipher.postKit`), which extracts `A`'s
  output bit from `pairOut o u`.

The machines:

* `B_ddh,b = Pre_ddh ⨟ ((F N A).inlineOracleInit (H b) [] E Q L ⨟ Post)` (`machDDH`),
* `B_kdf,b = Pre_kdf ⨟ ((F N A).inlineOracleInit (H b) [] E Q L ⨟ Post)` (`machKDF`),
* `B_s = fwdMachine Hf (F N A) [] Q L` (`machSS`, `Def_Foundations_InlineForward`).

Main results: `ddhLaw_machDDH`, `kdfLaw_machKDF`, `ssLaw_machSS` (the laws of
`Def_Foundations_Impl_ElGamal`), the cost bounds `cost_machDDH_le`, `cost_machKDF_le`,
`cost_machSS_le` (`≤ C · X^d · cost A` with constants depending only on the kits' constants), and
`reductions_of_kits`: `ElGamal.Reductions … (C X^d) (C X^d) (C X^d)` from the kits.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.ElGamalR

open SigabaNeo SigabaNeo.Inline Cslib Foundations.ElGamal Foundations.DLog
open scoped ENNReal

/-! ### The closed challenger on encoded states -/

/-- The states of the closed challenger: `A`'s input `a`, and `(v, k)` until the query is
answered. -/
abbrev St := List Bool × Option (List Bool × List Bool)

/-- The encoding of the states: `encodeTuple [a, v, k]` before, `encodeTuple [a]` after the
answer. -/
def encSt (s : St) : List Bool :=
  match s.2 with
  | some (v, k) => encodeTuple [s.1, v, k]
  | none => encodeTuple [s.1]

/-- **The closed challenger** with the bit `b`: channel `1` answers `A`'s input `a` (the state is
unchanged); channel `0` answers the first well-formed query `(m₀, m₁)` with `encodeTuple [v, c]`,
`c ← E_s(k, m_b)`, and forgets `(v, k)`; other queries get the empty word. -/
noncomputable def encOracle (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig) (b : Bool) :
    Fin 2 × List Bool → StateT St PMF (List Bool) := fun q s =>
  if q.1 = 1 then PMF.pure (s.1, s) else
    match s.2 with
    | none => PMF.pure ([], s)
    | some (v, k) =>
      match decodeArgs 2 q.2 with
      | some [m₀, m₁] =>
        if PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length then
          (Cipher.enc pC e k (if b then m₁ else m₀)).map fun c => (encodeTuple [v, c], (s.1, none))
        else PMF.pure ([], s)
      | _ => PMF.pure ([], s)

/-- The relabelling of the states of `hybOracle b v k` (answered or not). -/
def relab (a v k : List Bool) (d : Bool) : St := if d then (a, none) else (a, some (v, k))

theorem encOracle_relab (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig) (b : Bool)
    (a v k : List Bool) (q : Fin 1 × List Bool) (d : Bool) :
    encOracle p pC e b (q.1.castSucc, q.2) (relab a v k d) =
      (hybOracle p pC e b v k q d).map (fun x => (x.1, relab a v k x.2)) := by
  have h1 : (q.1.castSucc : Fin 2) ≠ 1 := by
    have : q.1 = 0 := Subsingleton.elim _ _
    rw [this]; decide
  cases d
  · rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
    all_goals try simp [encOracle, hybOracle, relab, h1, hq]
    by_cases hv : PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length
    · simp only [hv, and_self, if_true, PMF.map_comp]
      rfl
    · simp [hv]
  · simp [encOracle, hybOracle, relab, h1]

/-- Against the relabelled closed challenger (channel `0`), `A` runs as in the hybrids. -/
theorem runWith_encOracle (p : PKE.Params) (pC : Cipher.Params) (e : Impl Cipher.sig) (b : Bool)
    (A : Machine 1) (a v k : List Bool) :
    A.runWith (fun q => encOracle p pC e b (q.1.castSucc, q.2)) a (a, some (v, k)) =
      (A.runWith (hybOracle p pC e b v k) a false).map (fun x => (x.1, relab a v k x.2)) := by
  unfold Machine.runWith
  exact OneShot.runWith_relabel _ _ (relab a v k) (fun q d => encOracle_relab p pC e b a v k q d)
    _ false

/-! ### Lengths -/

theorem length_encodeTuple (xs : List (List Bool)) :
    (encodeTuple xs).length = (xs.map fun x => 2 * x.length + 1).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Tape.Prog.encodeTuple_cons, List.length_append, Tape.Prog.length_frame, ih]
    simp

theorem length_elt (P : ZpParams) (α : ℕ) : (P.elt α).length = P.width := by
  simp [ZpParams.elt, bitsLE]

/-- The length of `A`'s input `view (g^α)` (the same for every `α`). -/
def NA (P : ZpParams) (p : PKE.Params) : ℕ := (PKE.view p (P.elt 0)).length

theorem length_view (P : ZpParams) (p : PKE.Params) (α : ℕ) :
    (PKE.view p (P.elt α)).length = NA P p := by
  simp [NA, PKE.view, length_encodeTuple, length_elt]

/-- The clock of the KDF's machine. -/
def TK (h : Impl KDF.sig) : ℕ := (h.machine KDF.Alg.eval).time

/-- The clock of the cipher's encryption machine. -/
def TE (e : Impl Cipher.sig) : ℕ := (e.machine Cipher.Alg.enc).time

/-- The bound on the symmetric keys held by the challenger. -/
def NK (zLen : ℕ) (h : Impl KDF.sig) : ℕ := zLen + TK h

/-- An output word of a machine is at most its clock long. -/
theorem length_le_time_of_mem_run (M : Machine) (x w : List Bool) (hw : w ∈ (M.run x).support) :
    w.length ≤ M.time := by
  rw [Machine.run_eq_law, PMF.mem_support_map_iff] at hw
  obtain ⟨c, hc, rfl⟩ := hw
  have := Compose.length_output_of_mem_law M.machine M.time _ c hc
  simpa [Turing.MultiTapeMachine.initialConfig] using this

theorem length_getD_decodeTuple (n : ℕ) (w : List Bool) :
    ((decodeTuple n w).getD 0 []).length ≤ w.length := by
  unfold decodeTuple
  split_ifs with h
  · obtain ⟨hl, he⟩ := Classical.choose_spec h
    set xs := Classical.choose h
    rcases xs with _ | ⟨x, rest⟩
    · simp
    · have : (encodeTuple (x :: rest)).length = w.length := by rw [he]
      rw [length_encodeTuple] at this
      simp at this ⊢
      omega
  · cases n <;> simp

/-- The first output of an algorithm is at most its clock long. -/
theorem length_out1_le {Alg : Type} {sig : Alg → AlgSig} (impl : Impl sig) (a : Alg)
    (pw : List Bool) (xs : List (List Bool)) (y : List Bool) (hy : y ∈ (out1 impl a pw xs).support) :
    y.length ≤ (impl.machine a).time := by
  unfold out1 Impl.run at hy
  rw [PMF.map_comp, PMF.mem_support_map_iff] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  exact (length_getD_decodeTuple _ w).trans (length_le_time_of_mem_run _ _ w hw)

theorem length_enc_le (pC : Cipher.Params) (e : Impl Cipher.sig) (k m c : List Bool)
    (hc : c ∈ (Cipher.enc pC e k m).support) : c.length ≤ TE e :=
  length_out1_le e _ _ _ c hc

theorem length_eval_le (pK : KDF.Params) (h : Impl KDF.sig) (x y k : List Bool)
    (hk : k ∈ (KDF.eval pK h x y).support) : k.length ≤ TK h :=
  length_out1_le h _ _ _ k hk

/-! ### The invariant and the bounds of the closed challenger -/

/-- The invariant of the states: `A`'s input has at most `NA` bits, `v` at most `w` bits and the
key at most `NK` bits. -/
def InvSt (P : ZpParams) (p : PKE.Params) (zLen : ℕ) (h : Impl KDF.sig) (s : St) : Prop :=
  s.1.length ≤ NA P p ∧ ∀ v k, s.2 = some (v, k) → v.length ≤ P.width ∧ k.length ≤ NK zLen h

/-- The bound on the encoded states. -/
def EB (P : ZpParams) (p : PKE.Params) (zLen : ℕ) (h : Impl KDF.sig) : ℕ :=
  2 * NA P p + 2 * P.width + 2 * NK zLen h + 3

/-- The bound on the answers. -/
def LB (P : ZpParams) (p : PKE.Params) (e : Impl Cipher.sig) : ℕ :=
  NA P p + 2 * P.width + 2 * TE e + 2

theorem length_encSt_le (P : ZpParams) (p : PKE.Params) (zLen : ℕ) (h : Impl KDF.sig) (s : St)
    (hs : InvSt P p zLen h s) : (encSt s).length ≤ EB P p zLen h := by
  obtain ⟨a, x⟩ := s
  obtain ⟨ha, hx⟩ := hs
  rcases x with _ | ⟨v, k⟩
  · simp [encSt, length_encodeTuple, EB] at ha ⊢; omega
  · obtain ⟨hv, hk⟩ := hx v k rfl
    simp [encSt, length_encodeTuple, EB] at ha ⊢; omega

theorem encOracle_inv (P : ZpParams) (p : PKE.Params) (zLen : ℕ) (h : Impl KDF.sig)
    (pC : Cipher.Params) (e : Impl Cipher.sig) (b : Bool) (q : Fin 2 × List Bool) (s : St)
    (hs : InvSt P p zLen h s) :
    ∀ r ∈ (encOracle p pC e b q s).support, InvSt P p zLen h r.2 ∧ r.1.length ≤ LB P p e := by
  intro r hr
  obtain ⟨a, x⟩ := s
  have ha := hs.1
  unfold encOracle at hr
  by_cases h1 : q.1 = 1
  · rw [if_pos h1, PMF.mem_support_pure_iff] at hr; subst hr
    exact ⟨hs, by simp [LB] at ha ⊢; omega⟩
  · rw [if_neg h1] at hr
    rcases x with _ | ⟨v, k⟩
    · simp only [PMF.mem_support_pure_iff] at hr; subst hr
      exact ⟨hs, by simp⟩
    · have hv := (hs.2 v k rfl).1
      have hnone : InvSt P p zLen h (a, none) := ⟨ha, fun _ _ h => by simp at h⟩
      simp only at hr
      rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
      all_goals rw [hq] at hr
      all_goals try (simp only [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hs, by simp⟩)
      dsimp only at hr
      by_cases hval : PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length
      · rw [if_pos hval] at hr
        obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
        have hcl := length_enc_le pC e k _ c hc
        refine ⟨hnone, ?_⟩
        simp [length_encodeTuple, LB]
        omega
      · rw [if_neg hval, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hs, by simp⟩

/-! ### The kits -/

/-- **The fetch kit** (generic, for adversaries with one channel): `F N A` queries its new channel
`1` with the empty word and runs `A` on the answer (at most `N` bits), `A`'s channel being `0`. -/
structure FetchKit (c : ℕ) where
  /-- The transformer. -/
  F : ℕ → Machine 1 → Machine 2
  /-- Its law. -/
  law : ∀ (N : ℕ) (A : Machine 1) (σ : Type) (O : Fin 2 × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ), (∀ r ∈ (O (Fin.last 1, []) s).support, r.1.length ≤ N) →
    (F N A).runWith O x s =
      (O (Fin.last 1, []) s).bind fun r => A.runWith (fun q => O (q.1.castSucc, q.2)) r.1 r.2
  /-- Its cost. -/
  cost_le : ∀ (N : ℕ) (A : Machine 1), (F N A).cost ≤ c * (N + 1) * A.cost

/-- **The handler kit of the closed challenger** at the parameters of Theorem 11.5: routines
`H b o` realizing `encOracle b` on the encoded states satisfying `InvSt`, within
`q₀ + q₁ |query|` steps, with `3^m`, the numbers of states, `q₀` and `q₁` at most `c X^d`. -/
structure EncHandlerKit (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) (c d : ℕ) where
  /-- The number of scratch tapes. -/
  m : ℕ
  /-- The routines, per bit and channel. -/
  H : Bool → Fin 2 → Routine (m + 3)
  /-- The constant part of the halting bound. -/
  q₀ : ℕ
  /-- The slope of the halting bound. -/
  q₁ : ℕ
  /-- The routines realize the challenger. -/
  runs : ∀ b o q s, InvSt P p zLen h s →
    (H b o).RunsIn (q₀ + q₁ * q.length) (layout q [] (encSt s))
      ((encOracle p (cipherParams secS zLen p.msgLens) e b (o, q) s).map
        fun r => layout q r.1 (encSt r.2))
  bound_m : 3 ^ m ≤ c * sizeX P p secK secS zLen t h e ^ d
  bound_states : ∀ b o, (H b o).states ≤ c * sizeX P p secK secS zLen t h e ^ d
  bound_q₀ : q₀ ≤ c * sizeX P p secK secS zLen t h e ^ d
  bound_q₁ : q₁ ≤ c * sizeX P p secK secS zLen t h e ^ d

/-- **The preparation of the DDH wrapper**: on `g^α ‖ g^β ‖ g^γ`, the state word
`encodeTuple [view (g^α), g^β, k]` with `k ← H(g^β, g^γ)`. -/
structure PreDDHKit (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) (c d : ℕ) where
  /-- The machine. -/
  M : Machine
  /-- Its law. -/
  law : ∀ α β γ : ℕ, M.run (P.elt α ++ P.elt β ++ P.elt γ) =
    (KDF.eval (kdfParams P secK zLen) h (P.elt β) (P.elt γ)).map
      fun k => encSt (PKE.view p (P.elt α), some (P.elt β, k))
  /-- Its cost. -/
  cost_le : M.cost ≤ c * sizeX P p secK secS zLen t h e ^ d

/-- **The preparation of the KDF wrapper**: on the KDF challenge `encodeTuple [pw_K, g^β, z]`
(`|z| = ℓ`), it draws `α ← D` (`t` coins, reduced mod `q`) and outputs the state word
`encodeTuple [view (g^α), g^β, z]`. -/
structure PreKDFKit (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) (c d : ℕ) where
  /-- The machine. -/
  M : Machine
  /-- Its law. -/
  law : ∀ (β : ℕ) (z : List Bool), z.length = zLen →
    M.run (encodeTuple [KDF.paramsWord (kdfParams P secK zLen), P.elt β, z]) =
      (NumberKit.expSampler P.q t).map
        fun α => encSt (PKE.view p (P.elt α), some (P.elt β, z))
  /-- Its cost. -/
  cost_le : M.cost ≤ c * sizeX P p secK secS zLen t h e ^ d

/-! ### The closed part of the DDH and KDF wrappers -/

section Closed

variable {P : ZpParams} {p : PKE.Params} {secK secS zLen t : ℕ} {h : Impl KDF.sig}
  {e : Impl Cipher.sig} {cF cE dE : ℕ}

/-- **The inlined machine**: `F A` (fetching its input on channel `1`) with its queries answered
by the routines `H b`, the handler state starting as the machine's input. -/
noncomputable def inl (FK : FetchKit cF) (K : EncHandlerKit P p secK secS zLen t h e cE dE)
    (b : Bool) (A : Machine 1) : Machine :=
  (FK.F (NA P p) A).inlineOracleInit (K.H b) [] (EB P p zLen h) (K.q₀ + K.q₁ * 2) (LB P p e)

theorem handlesP_kit (FK : FetchKit cF) (K : EncHandlerKit P p secK secS zLen t h e cE dE)
    (b : Bool) (A : Machine 1) :
    HandlesP (FK.F (NA P p) A) (K.H b) (encOracle p (cipherParams secS zLen p.msgLens) e b) encSt
      (InvSt P p zLen h) K.q₀ K.q₁ (LB P p e) where
  runs o q s _ hs := K.runs b o q s hs
  inv o q s _ hs := encOracle_inv P p zLen h _ e b (o, q) s hs

/-- **The law of the inlined machine** on the state `(a, v, k)`: `A` runs on `a` against the
hybrid challenger `hybOracle b v k`. -/
theorem run_inl (FK : FetchKit cF) (K : EncHandlerKit P p secK secS zLen t h e cE dE) (b : Bool)
    (A : Machine 1) (a v k : List Bool) (hs : InvSt P p zLen h (a, some (v, k))) :
    (inl FK K b A).run (encSt (a, some (v, k))) =
      (A.runWith (hybOracle p (cipherParams secS zLen p.msgLens) e b v k) a false).map
        (fun x => pairOut x.1 (encSt (relab a v k x.2))) := by
  have hl : Fin.last 1 = (1 : Fin 2) := rfl
  rw [inl, Machine.run_inlineOracleInitP _ _ _ _ encSt (InvSt P p zLen h) _ _ _ _
    (handlesP_kit FK K b A) (length_encSt_le P p zLen h) _ hs _ rfl]
  rw [FK.law _ _ _ _ _ _ (fun r hr => ?_)]
  · simp only [hl, encOracle, if_true, PMF.pure_bind]
    rw [runWith_encOracle, PMF.map_comp]
    rfl
  · simp only [hl, encOracle, if_true, PMF.mem_support_pure_iff] at hr
    subst hr
    exact hs.1

/-- The length bound of the inputs of the post-processor. -/
def postN (P : ZpParams) (p : PKE.Params) (zLen : ℕ) (h : Impl KDF.sig) (A : Machine 1) : ℕ :=
  A.time + 2 + 2 * EB P p zLen h

/-- **The closed part of the wrapper**: the inlined machine, then the post-processor. -/
noncomputable def red (FK : FetchKit cF) (K : EncHandlerKit P p secK secS zLen t h e cE dE)
    (Post : StreamCipher.PostKit) (b : Bool) (A : Machine 1) : Machine :=
  (inl FK K b A).andThenLin (Post.M (postN P p zLen h A))

theorem length_pairOut (o u : List Bool) : (pairOut o u).length = o.length + 2 + 2 * u.length := by
  simp only [pairOut, List.length_append, List.length_cons]
  have : (dbl u).length = 2 * u.length := by
    simp [dbl, List.length_flatMap]; ring
  omega

/-- **The acceptance of the closed part** on the state `(a, v, k)` is the probability that `A`
outputs `1` against `hybOracle b v k`. -/
theorem accept_red (FK : FetchKit cF) (K : EncHandlerKit P p secK secS zLen t h e cE dE)
    (Post : StreamCipher.PostKit) (b : Bool) (A : Machine 1) (a v k : List Bool)
    (hs : InvSt P p zLen h (a, some (v, k))) :
    (red FK K Post b A).run (encSt (a, some (v, k))) [true] =
      (A.runWith (hybOracle p (cipherParams secS zLen p.msgLens) e b v k) a false).toOuterMeasure
        win := by
  unfold red
  rw [Machine.run_andThenLin, run_inl FK K b A a v k hs, PMF.bind_map, PMF.bind_apply,
    PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ (A.runWith (hybOracle p (cipherParams secS zLen p.msgLens) e b v k) a
    false).support
  · have hinv : InvSt P p zLen h (relab a v k x.2) := by
      unfold relab; split_ifs
      · exact ⟨hs.1, fun _ _ h => by simp at h⟩
      · exact hs
    have hlen : (pairOut x.1 (encSt (relab a v k x.2))).length ≤ postN P p zLen h A := by
      have h1 := StreamCipher.length_output_le A _ _ _ x hx
      have h2 := length_encSt_le P p zLen h _ hinv
      rw [length_pairOut]; unfold postN; omega
    simp only [Function.comp_apply]
    rw [Post.law _ _ _ hlen]
    by_cases ho : x.1 = [true]
    · simp [ho, win, Set.indicator]
    · simp [ho, win, Set.indicator]
  · have h0 := (PMF.apply_eq_zero_iff _ _).mpr hx
    simp [Set.indicator, h0]

end Closed

/-! ### The DDH and KDF wrappers -/

section Wrappers

variable {P : ZpParams} {p : PKE.Params} {secK secS zLen t : ℕ} {h : Impl KDF.sig}
  {e : Impl Cipher.sig} {cF cE dE cP dP : ℕ}

/-- **The DDH wrapper** `B_ddh,b`. -/
noncomputable def machDDH (Pre : PreDDHKit P p secK secS zLen t h e cP dP) (FK : FetchKit cF)
    (K : EncHandlerKit P p secK secS zLen t h e cE dE) (Post : StreamCipher.PostKit) (b : Bool)
    (A : Machine 1) : Machine :=
  Pre.M.andThenLin (red FK K Post b A)

/-- **The KDF wrapper** `B_kdf,b`. -/
noncomputable def machKDF (Pre : PreKDFKit P p secK secS zLen t h e cP dP) (FK : FetchKit cF)
    (K : EncHandlerKit P p secK secS zLen t h e cE dE) (Post : StreamCipher.PostKit) (b : Bool)
    (A : Machine 1) : Machine :=
  Pre.M.andThenLin (red FK K Post b A)

/-- **`B_ddh,b` has the law of the DDH wrapper.** -/
theorem ddhLaw_machDDH (Pre : PreDDHKit P p secK secS zLen t h e cP dP) (FK : FetchKit cF)
    (K : EncHandlerKit P p secK secS zLen t h e cE dE) (Post : StreamCipher.PostKit) (b : Bool)
    (A : Machine 1) :
    DDHLaw P p (kdfParams P secK zLen) h (cipherParams secS zLen p.msgLens) e A b
      (machDDH Pre FK K Post b A) := by
  intro α β γ
  unfold machDDH
  rw [Machine.run_andThenLin, Pre.law, PMF.bind_map]
  refine bind_apply_eq_outer _ _ _ _ fun k hk => ?_
  simp only [Function.comp_apply]
  refine accept_red FK K Post b A _ _ _ ⟨(length_view P p α).le, fun v' k' hvk => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hvk
  obtain ⟨rfl, rfl⟩ := hvk
  exact ⟨(length_elt P β).le, (length_eval_le _ h _ _ k hk).trans (by unfold NK; omega)⟩

/-- **`B_kdf,b` has the law of the KDF wrapper** (with the sampler `D = expSampler q t`). -/
theorem kdfLaw_machKDF (Pre : PreKDFKit P p secK secS zLen t h e cP dP) (FK : FetchKit cF)
    (K : EncHandlerKit P p secK secS zLen t h e cE dE) (Post : StreamCipher.PostKit) (b : Bool)
    (A : Machine 1) :
    KDFLaw P p (kdfParams P secK zLen) (cipherParams secS zLen p.msgLens) e
      (NumberKit.expSampler P.q t) A b (machKDF Pre FK K Post b A) := by
  intro β z hz
  unfold machKDF
  rw [Machine.run_andThenLin, Pre.law β z hz, PMF.bind_map]
  refine bind_apply_eq_outer _ _ _ _ fun α _ => ?_
  simp only [Function.comp_apply]
  refine accept_red FK K Post b A _ _ _ ⟨(length_view P p α).le, fun v' k' hvk => ?_⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hvk
  obtain ⟨rfl, rfl⟩ := hvk
  refine ⟨(length_elt P β).le, ?_⟩
  have : z.length = zLen := hz
  unfold NK; omega

end Wrappers

/-! ### The cipher adversary: forwarding -/

/-- The states of the forwarding handlers: `none` before the input query; `some (a, some v)` with
`A`'s input `a` and `v = g^β` before the answer; `some (a, none)` after it. -/
abbrev FSt := Option (List Bool × Option (List Bool))

/-- The encoding of the forwarding states. -/
def encF : FSt → List Bool
  | none => []
  | some (a, some v) => encodeTuple [a, v]
  | some (a, none) => encodeTuple [a]

/-- The invariant of the forwarding states. -/
def InvF (P : ZpParams) (p : PKE.Params) (s : FSt) : Prop :=
  ∀ a x, s = some (a, x) → a.length ≤ NA P p ∧ ∀ v, x = some v → v.length ≤ P.width

/-- **The joint oracle of the cipher adversary** against the host's challenger `O'`: channel `1`
draws `α, β ← D` at its first query and answers `view (g^α)` (later: the same word); channel `0`
forwards the first well-formed query `(m₀, m₁)` to the host and answers `encodeTuple [g^β, c]` for
the host's answer `c`; other queries get the empty word and change nothing. -/
noncomputable def fwdOracle (P : ZpParams) (p : PKE.Params) (D : PMF ℕ) {τ : Type}
    (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 2 × List Bool → StateT (FSt × τ) PMF (List Bool) := fun q st =>
  if q.1 = 1 then
    match st.1 with
    | none => D.bind fun α => D.bind fun β =>
        PMF.pure (PKE.view p (P.elt α), (some (PKE.view p (P.elt α), some (P.elt β)), st.2))
    | some (a, _) => PMF.pure (a, st)
  else
    match st.1 with
    | some (a, some v) =>
      match decodeArgs 2 q.2 with
      | some [m₀, m₁] =>
        if PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length then
          (O' (0, q.2) st.2).map fun r => (encodeTuple [v, r.1], (some (a, none), r.2))
        else PMF.pure ([], st)
      | _ => PMF.pure ([], st)
    | _ => PMF.pure ([], st)

/-- **The forwarding handler kit** of the cipher adversary: forwarding routines realizing
`fwdOracle` (with `D = expSampler q t`) against every host oracle whose answers have at most
`TE e` bits, on the encoded states satisfying `InvF`; `3^m`, the numbers of states and the clocks
are at most `c X^d`. -/
structure FwdHandlerKit (P : ZpParams) (p : PKE.Params) (secK secS zLen t : ℕ) (h : Impl KDF.sig)
    (e : Impl Cipher.sig) (c d : ℕ) where
  /-- The number of scratch tapes. -/
  m : ℕ
  /-- The forwarding routines, per channel. -/
  Hf : Fin 2 → Relay.FwdRoutine (m + 3) 1
  /-- The routines realize the joint oracle. -/
  runs : ∀ (τ : Type) (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)),
    (∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ TE e) →
    ∀ o q s, InvF P p s →
      Relay.FwdRuns O' (Hf o) (layout q [] (encF s))
        (fun u => (fwdOracle P p (NumberKit.expSampler P.q t) O' (o, q) (s, u)).map
          fun r => (layout q r.1 (encF r.2.1), r.2.2))
  bound_m : 3 ^ m ≤ c * sizeX P p secK secS zLen t h e ^ d
  bound_states : ∀ o, Fintype.card (Hf o).State ≤ c * sizeX P p secK secS zLen t h e ^ d
  bound_time : ∀ o, (Hf o).time ≤ c * sizeX P p secK secS zLen t h e ^ d

section SS

variable {P : ZpParams} {p : PKE.Params} {secK secS zLen t : ℕ} {h : Impl KDF.sig}
  {e : Impl Cipher.sig} {cF cW dW : ℕ}

/-- **The cipher adversary** `B_s`: `F A` with its queries answered by the forwarding routines. -/
noncomputable def machSS (FK : FetchKit cF) (KF : FwdHandlerKit P p secK secS zLen t h e cW dW)
    (A : Machine 1) : Machine 1 :=
  InlineFwd.fwdMachine KF.Hf (FK.F (NA P p) A) [] (cW * sizeX P p secK secS zLen t h e ^ dW)
    (LB P p e)

/-- The relabelling of the states of `hybOracle b v z` into the joint states. -/
def relabF (a v : List Bool) (d : Bool) : FSt × Bool :=
  if d then (some (a, none), true) else (some (a, some v), false)

theorem fwdOracle_relab (P : ZpParams) (p : PKE.Params) (D : PMF ℕ) (secS zLen : ℕ)
    (e : Impl Cipher.sig) (b : Bool) (z a v : List Bool) (q : Fin 1 × List Bool) (d : Bool) :
    fwdOracle P p D (Cipher.ssOracle (cipherParams secS zLen p.msgLens) e b z) (q.1.castSucc, q.2)
        (relabF a v d) =
      (hybOracle p (cipherParams secS zLen p.msgLens) e b v z q d).map
        (fun x => (x.1, relabF a v x.2)) := by
  have h1 : (q.1.castSucc : Fin 2) ≠ 1 := by
    have : q.1 = 0 := Subsingleton.elim _ _
    rw [this]; decide
  cases d
  · rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
    all_goals try simp [fwdOracle, hybOracle, relabF, h1, hq]
    by_cases hv : PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length
    · have hv' : Cipher.IsMsg (cipherParams secS zLen p.msgLens) m₀ ∧
          Cipher.IsMsg (cipherParams secS zLen p.msgLens) m₁ ∧ m₀.length = m₁.length := hv
      simp only [hv, hv', and_self, if_true, Cipher.ssOracle, hq, Bool.false_eq_true, ite_false,
        PMF.map_comp]
      rfl
    · have hv' : ¬ (Cipher.IsMsg (cipherParams secS zLen p.msgLens) m₀ ∧
          Cipher.IsMsg (cipherParams secS zLen p.msgLens) m₁ ∧ m₀.length = m₁.length) := hv
      simp [hv]
  · simp [fwdOracle, hybOracle, relabF, h1]

/-- The event "the output is `1`", for any state type. -/
def winOf (α : Type) : Set (List Bool × α) := {x | x.1 = [true]}

/-- Probabilities of `win` are unchanged by a map that keeps the output. -/
theorem outer_win_map {α β : Type} (μ : PMF (List Bool × α)) (f : List Bool × α → List Bool × β)
    (hf : ∀ x, (f x).1 = x.1) : (μ.map f).toOuterMeasure (winOf β) = μ.toOuterMeasure (winOf α) := by
  rw [PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp [winOf, hf]

theorem ssOracle_answer_le (pC : Cipher.Params) (e : Impl Cipher.sig) (b : Bool) (z : List Bool)
    (q : Fin 1 × List Bool) (u : Bool) :
    ∀ r ∈ (Cipher.ssOracle pC e b z q u).support, r.1.length ≤ TE e := by
  intro r hr
  unfold Cipher.ssOracle at hr
  by_cases hu : u = true
  · rw [if_pos hu, PMF.mem_support_pure_iff] at hr; subst hr; simp
  · rw [if_neg hu] at hr
    rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
    all_goals rw [hq] at hr
    all_goals try (simp only [PMF.mem_support_pure_iff] at hr; subst hr; simp; done)
    dsimp only at hr
    by_cases hval : Cipher.IsMsg pC m₀ ∧ Cipher.IsMsg pC m₁ ∧ m₀.length = m₁.length
    · rw [if_pos hval] at hr
      obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      exact length_enc_le pC e z _ c hc
    · rw [if_neg hval, PMF.mem_support_pure_iff] at hr; subst hr; simp

theorem fwdOracle_inv (P : ZpParams) (p : PKE.Params) (D : PMF ℕ) {τ : Type}
    (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ TE e) (q : Fin 2 × List Bool) (s : FSt)
    (u : τ) (hs : InvF P p s) :
    ∀ r ∈ (fwdOracle P p D O' q (s, u)).support, InvF P p r.2.1 ∧ r.1.length ≤ LB P p e := by
  intro r hr
  unfold fwdOracle at hr
  by_cases h1 : q.1 = 1
  · rw [if_pos h1] at hr
    rcases s with _ | ⟨a, x⟩
    · simp only at hr
      obtain ⟨α, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
      obtain ⟨β, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
      rw [PMF.mem_support_pure_iff] at hr; subst hr
      refine ⟨fun a' x' hax => ?_, ?_⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at hax
        obtain ⟨rfl, rfl⟩ := hax
        exact ⟨(length_view P p α).le, fun v hv => by
          simp only [Option.some.injEq] at hv; subst hv; exact (length_elt P β).le⟩
      · simp only [length_view, LB]; omega
    · simp only [PMF.mem_support_pure_iff] at hr; subst hr
      exact ⟨hs, by have := (hs a x rfl).1; simp only [LB]; omega⟩
  · rw [if_neg h1] at hr
    rcases s with _ | ⟨a, _ | v⟩
    · simp only [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hs, by simp⟩
    · simp only [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hs, by simp⟩
    · have ha := (hs a (some v) rfl).1
      have hv := (hs a (some v) rfl).2 v rfl
      simp only at hr
      rcases hq : decodeArgs 2 q.2 with _ | ⟨_ | ⟨m₀, _ | ⟨m₁, _ | ⟨m₂, rest⟩⟩⟩⟩
      all_goals rw [hq] at hr
      all_goals try (simp only [PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hs, by simp⟩)
      dsimp only at hr
      by_cases hval : PKE.IsMsg p m₀ ∧ PKE.IsMsg p m₁ ∧ m₀.length = m₁.length
      · rw [if_pos hval] at hr
        obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
        have hcl := hO' _ _ r' hr'
        refine ⟨fun a' x' hax => ?_, ?_⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at hax
          obtain ⟨rfl, rfl⟩ := hax
          exact ⟨ha, fun v' hv' => by simp at hv'⟩
        · simp [length_encodeTuple, LB]; omega
      · rw [if_neg hval, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨hs, by simp⟩

/-- **`B_s` has the law of the cipher adversary.** -/
theorem ssLaw_machSS (FK : FetchKit cF) (KF : FwdHandlerKit P p secK secS zLen t h e cW dW)
    (A : Machine 1) :
    SSLaw P p (cipherParams secS zLen p.msgLens) e (NumberKit.expSampler P.q t) A
      (machSS FK KF A) := by
  intro b z _
  set pC := cipherParams secS zLen p.msgLens
  set D := NumberKit.expSampler P.q t
  set O' := Cipher.ssOracle pC e b z
  have hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ TE e :=
    fun q u => ssOracle_answer_le pC e b z q u
  have hl : Fin.last 1 = (1 : Fin 2) := rfl
  unfold machSS
  rw [InlineFwd.runWith_fwdMachine KF.Hf (FK.F (NA P p) A) [] _ (LB P p e) O' encF (InvF P p)
    (fwdOracle P p D O') KF.bound_time
    (fun o q s _ hs => KF.runs _ O' hO' o q s hs)
    (fun o q s u _ hs => fwdOracle_inv P p D O' hO' (o, q) s u hs) none
    (fun a x h => by simp at h) rfl (Cipher.paramsWord pC) false]
  refine (outer_win_map _ (fun r : List Bool × (FSt × Bool) => (r.1, r.2.2))
    (fun x => rfl)).trans ?_
  rw [FK.law _ _ _ _ _ _ (fun r hr => ?_)]
  · simp only [hl, fwdOracle, if_true, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun α => ?_
    congr 1
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun β => ?_
    congr 1
    have := OneShot.runWith_relabel (fun q => hybOracle p pC e b (P.elt β) z q)
      (fun q => fwdOracle P p D O' (q.1.castSucc, q.2)) (relabF (PKE.view p (P.elt α)) (P.elt β))
      (fun q d => fwdOracle_relab P p D secS zLen e b z _ _ q d)
      (A.machine.runOracle A.time (PKE.view p (P.elt α))) false
    unfold trial
    unfold Machine.runWith
    rw [show relabF (PKE.view p (P.elt α)) (P.elt β) false =
      (some (PKE.view p (P.elt α), some (P.elt β)), false) from rfl] at this
    rw [this]
    exact outer_win_map _ _ (fun x => rfl)
  · simp only [hl, fwdOracle, if_true] at hr
    obtain ⟨α, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain ⟨β, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    rw [PMF.mem_support_pure_iff] at hr; subst hr
    exact (length_view P p α).le

end SS

end Foundations.ElGamalR
