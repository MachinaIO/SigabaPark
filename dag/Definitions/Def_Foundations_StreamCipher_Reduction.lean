import Definitions.Def_Foundations_Impl_StreamCipher
import SigabaNeoStd.Machines.Inline.InitPerQuery
import SigabaNeoStd.Machines.Compose.LinCost

/-!
# The PRG adversary of Theorem 3.1 as an explicit machine (oracle inlining)

Boneh–Shoup (v0.6), proof of Theorem 3.1, Figure 3.4 (p. 51): the PRG adversary `B` receives
`r ∈ {0,1}^L` from its challenger and plays the challenger of Attack Game 2.1 for `A`: it answers
the query `(m₀, m₁)` with `r[0 .. v − 1] ⊕ m_b`, and outputs what `A` outputs (for a fixed `b`;
see `Def_Foundations_Impl_StreamCipher`).

Here `B_b` is the machine

  `(A.inlineOracleInit (H b) w₀ E Q L).andThenLin (Post n)`

of the core's oracle-inlining kit (`SigabaNeoStd.Machines.Inline`) and sequential composition
(`SigabaNeoStd.Machines.Compose`):

* the inlined machine runs `A` on the fixed word `w₀ = paramsWord p` (the cipher's parameters), its
  queries answered by the handler routine `H b`, the handler state starting as `B`'s input, the PRG
  challenge `(params', r)`; it outputs `pairOut o u`, `o` the output of `A` and `u` the final state;
* `Post n` outputs `[true]` exactly on the words `pairOut [true] u`.

The oracle realized by the handler is `redOracle p b` on states `Option (List Bool)`: `some r`
before the answer (encoded as the challenge `(params', r)` itself, so that the initial state is
`B`'s input), `none` after it (encoded as the empty word). `runWith_redOracle`: against it, `A` has
the law it has against `streamOracle p b r` (`Def_Foundations_Impl_StreamCipher`), up to the
relabelling of the states.

**What is proved here, for any handler and any post-processor with the stated specifications**
(`HandlerKit`, `PostKit`):

* `reductionLaw_red`: `B_b` has the reduction law `ReductionLaw` of the hybrid argument;
* `cost_red_le`: `cost B_b ≤ redFactor K P b · cost A`, where `redFactor` depends only on the kits
  and the parameters (not on `A`): the inlining costs a factor (`Machine.cost_inlineOracleInitP_le`),
  the composition with `Post` adds `11 ·` the time of the inlined machine, the (linear) time of
  `Post` and `498960 · cost · descLen(Post)` (`Machine.descLen_andThenLin_le`);
* `semanticallySecure_of_kits`: **Theorem 3.1 with explicit reduction machines.** A stream
  implementation of a well-formed, secure PRG with `λ'` bits is semantically secure with `λ` bits
  whenever `2^(λ + 2) · (redFactor K P false + redFactor K P true) ≤ 2^λ'`.

The handler routines (`HandlerKit`: a tape program that parses the query `encodeTuple [m₀, m₁]`
with its validity, checks the lengths, reads `r` from the state and writes `r ⊕ m_b`, within
`q₀ + q₁ |query|` steps) and the post-processor (`PostKit`) are specifications here; their
construction is a separate step.

**Modelling choices.** The handler kit is asked to work for **every** query (not only those of at
most `A.time` bits), so that one kit serves every adversary. `Post` is a family `Post n` (`n` bounds
the length of its input): its clock may grow linearly in `n`, its description length may not.
-/

namespace Foundations

open SigabaNeo SigabaNeo.Inline Cslib

namespace OneShot

variable {Q α : Type}

/-- **Relabelling the oracle state.** If `O'` from the state `f s` behaves as `O` from `s` with
the new state relabelled by `f`, every program has the same law against both, up to `f`. -/
theorem runWith_relabel {σ τ : Type} (O : Q → StateT σ PMF (List Bool))
    (O' : Q → StateT τ PMF (List Bool)) (f : σ → τ)
    (h : ∀ q s, O' q (f s) = (O q s).map (fun x => (x.1, f x.2)))
    (P : ProbOracleComp (fun _ : Q => List Bool) α) (s : σ) :
    ProbOracleComp.runWith O' P (f s) =
      (ProbOracleComp.runWith O P s).map (fun x => (x.1, f x.2)) := by
  induction P using ProbOracleComp.induction generalizing s with
  | pure a => simp
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x s)
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    erw [h q s]
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun x => ih x.1 x.2)

end OneShot

namespace StreamCipher

/-! ### The challenger as an oracle on encoded states -/

/-- The challenger of the hybrids with the bit `b`, on the states `some r` (the pad `r`, not yet
used) and `none` (answered). -/
noncomputable def redOracle (p : Cipher.Params) (b : Bool) :
    Fin 1 × List Bool → StateT (Option (List Bool)) PMF (List Bool) := fun q st =>
  match st with
  | none => PMF.pure ([], none)
  | some r => (streamOracle p b r q false).map (fun x => (x.1, if x.2 then none else some r))

/-- The encoding of the states on the handler's state tape: the PRG challenge `(params', r)` for
`some r` (so that the initial state is the reduction's input), the empty word for `none`. -/
def encSt (pG : PRG.Params) (st : Option (List Bool)) : List Bool :=
  match st with
  | none => []
  | some r => PRG.challengeWord pG r

/-- The invariant of the states: the pad has `L` bits. -/
def InvSt (pG : PRG.Params) (st : Option (List Bool)) : Prop :=
  ∀ r, st = some r → r.length = pG.outLen

/-- The bound on the encoded states: the length of the challenge of a pad of `L` bits. -/
def stBound (pG : PRG.Params) : ℕ := (PRG.challengeWord pG (List.replicate pG.outLen false)).length

theorem length_challengeWord (pG : PRG.Params) (r : List Bool) :
    (PRG.challengeWord pG r).length = 2 * (PRG.paramsWord pG).length + 2 * r.length + 2 := by
  simp only [PRG.challengeWord, Tape.Prog.encodeTuple_cons, Tape.Prog.encodeTuple_nil,
    List.length_append, Tape.Prog.length_frame, List.length_nil]
  ring

theorem length_encSt_le (pG : PRG.Params) (st : Option (List Bool)) (h : InvSt pG st) :
    (encSt pG st).length ≤ stBound pG := by
  rcases st with _ | r
  · simp [encSt]
  · simp only [encSt, stBound, length_challengeWord, List.length_replicate, h r rfl, le_refl]

/-- The relabelling of the states of `streamOracle p b r` (`false`: not answered) into those of
`redOracle p b`. -/
def relabel (r : List Bool) (done : Bool) : Option (List Bool) := if done then none else some r

theorem redOracle_relabel (p : Cipher.Params) (b : Bool) (r : List Bool) (q : Fin 1 × List Bool)
    (s : Bool) :
    redOracle p b q (relabel r s) =
      (streamOracle p b r q s).map (fun x => (x.1, relabel r x.2)) := by
  cases s
  · simp only [relabel, Bool.false_eq_true, ite_false, redOracle]
  · simp [relabel, redOracle, streamOracle]

/-- **Against `redOracle p b` from `some r`, `A` has its law against `streamOracle p b r`.** -/
theorem runWith_redOracle (p : Cipher.Params) (b : Bool) (A : Machine 1) (w : List Bool)
    (r : List Bool) :
    A.runWith (redOracle p b) w (some r) =
      (A.runWith (streamOracle p b r) w false).map (fun x => (x.1, relabel r x.2)) := by
  unfold Machine.runWith
  exact OneShot.runWith_relabel _ _ (relabel r) (redOracle_relabel p b r) _ false

/-! ### The specifications of the parts -/

/-- **Handler routines** for `redOracle p b`, one per bit: from the query `q`, an empty answer and
an encoded state satisfying the invariant, the routine halts within `q₀ + q₁ |q|` steps with the
answer and the new encoded state of the oracle on its tapes. -/
structure HandlerKit (p : Cipher.Params) (pG : PRG.Params) (m : ℕ) where
  /-- The handler routine of the only channel, for the bit `b`. -/
  H : Bool → Fin 1 → Routine (m + 3)
  /-- The constant part of the halting bound. -/
  q₀ : ℕ
  /-- The slope of the halting bound in the query length. -/
  q₁ : ℕ
  /-- The routines realize the oracle. -/
  runs : ∀ b o q st, InvSt pG st →
    (H b o).RunsIn (q₀ + q₁ * q.length) (layout q [] (encSt pG st))
      ((redOracle p b (o, q) st).map (fun x => layout q x.1 (encSt pG x.2)))

/-- **The post-processor**: `Post n` outputs `[true]` with probability `1` on `pairOut [true] u`
and with probability `0` on `pairOut o u` for `o ≠ [true]`, for inputs of at most `n` bits; its
clock is linear in `n` and its description length bounded. -/
structure PostKit where
  /-- The machine for inputs of at most `n` bits. -/
  M : ℕ → Machine
  /-- The constant part of the clock. -/
  c₀ : ℕ
  /-- The slope of the clock. -/
  c₁ : ℕ
  /-- The bound on the description length. -/
  D : ℕ
  /-- The output law. -/
  law : ∀ n o u, (pairOut o u).length ≤ n →
    (M n).run (pairOut o u) [true] = if o = [true] then 1 else 0
  /-- The clock. -/
  time_le : ∀ n, (M n).time ≤ c₁ * n + c₀
  /-- The description length. -/
  descLen_le : ∀ n, (M n).descLen ≤ D

theorem HandlerKit.handlesP {p : Cipher.Params} {pG : PRG.Params} {m : ℕ}
    (K : HandlerKit p pG m) (hmsg : ∀ m, Cipher.IsMsg p m → m.length ≤ pG.outLen) (b : Bool)
    (A : Machine 1) :
    HandlesP A (K.H b) (redOracle p b) (encSt pG) (InvSt pG) K.q₀ K.q₁ pG.outLen where
  runs o q st _ hs := K.runs b o q st hs
  inv o q st _ hs x hx := by
    rcases st with _ | r
    · simp only [redOracle, PMF.mem_support_pure_iff] at hx
      subst hx
      exact ⟨fun r h => by simp at h, by simp⟩
    · have hr := hs r rfl
      simp only [redOracle] at hx
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      rcases streamOracle_fresh p (o, q) with h0 | ⟨m₀, m₁, hv, -, h1⟩
      · rw [h0 b r, PMF.mem_support_pure_iff] at hy
        subst hy
        exact ⟨fun r' h => by simp at h; rw [← h]; exact hr, by simp⟩
      · rw [h1 b r, PMF.mem_support_pure_iff] at hy
        subst hy
        refine ⟨fun r' h => by simp at h, ?_⟩
        simp only [OTP.length_xorWord]
        cases b
        · exact hmsg m₀ hv.1
        · exact hmsg m₁ hv.2.1

/-! ### The reduction machine -/

/-- The length bound of the inputs of `Post` in the reduction from `A`. -/
def postLen (pG : PRG.Params) (A : Machine 1) : ℕ := A.time + 2 + 2 * stBound pG

/-- **The PRG adversary `B_b`** built from `A`. -/
noncomputable def red {p : Cipher.Params} {pG : PRG.Params} {m : ℕ} (K : HandlerKit p pG m)
    (P : PostKit) (b : Bool) (A : Machine 1) : Machine :=
  (A.inlineOracleInit (K.H b) (Cipher.paramsWord p) (stBound pG) (K.q₀ + K.q₁ * 1)
    pG.outLen).andThenLin (P.M (postLen pG A))

/-- The output of an oracle machine has at most `time` bits. -/
theorem length_output_le {σ : Type} (A : Machine 1)
    (oracle : Fin 1 × List Bool → StateT σ PMF (List Bool)) (x : List Bool) (s₀ : σ) :
    ∀ r ∈ (A.runWith oracle x s₀).support, r.1.length ≤ A.time := by
  intro r hr
  unfold Machine.runWith at hr
  rw [Turing.MultiTapePTM.runOracle_eq_map, ProbOracleComp.runWith_map] at hr
  obtain ⟨⟨c, s⟩, hcs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
  have := Turing.MultiTapePTM.length_output_le_of_mem_support_runOracleConfigFrom A.machine
    oracle A.time _ s₀ hcs
  simpa [Turing.MultiTapeMachine.initialConfig] using this

/-- **The reduction law of `B_b`.** -/
theorem reductionLaw_red {p : Cipher.Params} {pG : PRG.Params} {m : ℕ} (K : HandlerKit p pG m)
    (P : PostKit) (hmsg : ∀ m, Cipher.IsMsg p m → m.length ≤ pG.outLen) (b : Bool)
    (A : Machine 1) : ReductionLaw p pG A b (red K P b A) := by
  intro r hr
  have hinl := A.run_inlineOracleInitP (K.H b) (Cipher.paramsWord p) (redOracle p b)
    (encSt pG) (InvSt pG) (stBound pG) K.q₀ K.q₁ pG.outLen (K.handlesP hmsg b A)
    (length_encSt_le pG) (some r) (fun r' h => by cases h; exact hr) _ rfl
  unfold red
  rw [show PRG.challengeWord pG r = encSt pG (some r) from rfl, Machine.run_andThenLin, hinl, runWith_redOracle, PMF.map_comp, PMF.bind_map,
    PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ (A.runWith (streamOracle p b r) (Cipher.paramsWord p) false).support
  · have hlen : (pairOut x.1 (encSt pG (relabel r x.2))).length ≤ postLen pG A := by
      have h1 := length_output_le A _ _ _ x hx
      have h2 : (encSt pG (relabel r x.2)).length ≤ stBound pG := by
        refine length_encSt_le pG _ fun r' h => ?_
        unfold relabel at h
        split_ifs at h
        cases h; exact hr
      simp only [pairOut, List.length_append, List.length_cons, postLen]
      have : (dbl (encSt pG (relabel r x.2))).length =
          2 * (encSt pG (relabel r x.2)).length := by
        simp [dbl, List.length_flatMap]
        ring
      omega
    simp only [Function.comp_apply]
    rw [P.law _ _ _ hlen]
    by_cases ho : x.1 = [true]
    · simp [ho, Set.indicator]
    · simp [ho, Set.indicator]
  · have h0 := (PMF.apply_eq_zero_iff _ _).mpr hx
    simp [Set.indicator, h0]

/-- The factor of the cost of the inlined machine. -/
def inlFactor {p : Cipher.Params} {pG : PRG.Params} {m : ℕ} (K : HandlerKit p pG m) (b : Bool) :
    ℕ :=
  initFactorP (K.H b) K.q₀ K.q₁ pG.outLen (Cipher.paramsWord p).length (stBound pG)

/-- **The factor of the reduction**: `cost B_b ≤ redFactor K P b · cost A`. -/
def redFactor {p : Cipher.Params} {pG : PRG.Params} {m : ℕ} (K : HandlerKit p pG m)
    (P : PostKit) (b : Bool) : ℕ :=
  498960 * P.D * inlFactor K b + 11 * inlFactor K b + P.c₁ +
    (10 + P.c₀ + P.c₁ * (2 + 2 * stBound pG))

/-- **The cost of `B_b`** is at most `redFactor K P b · cost A`. -/
theorem cost_red_le {p : Cipher.Params} {pG : PRG.Params} {m : ℕ} (K : HandlerKit p pG m)
    (P : PostKit) (b : Bool) (A : Machine 1) : (red K P b A).cost ≤ redFactor K P b * A.cost := by
  set I := A.inlineOracleInit (K.H b) (Cipher.paramsWord p) (stBound pG) (K.q₀ + K.q₁ * 1)
    pG.outLen with hI
  have hIc : I.cost ≤ inlFactor K b * A.cost := A.cost_inlineOracleInitP_le _ _ _ _ _ _
  have hIt : I.time ≤ I.cost := Machine.time_le_cost I
  have ht := Machine.time_andThenLin_le I (P.M (postLen pG A))
  have hd := Machine.descLen_andThenLin_le I (P.M (postLen pG A))
  have hPt := P.time_le (postLen pG A)
  have hPd := P.descLen_le (postLen pG A)
  have hA1 : 1 ≤ A.cost := Machine.one_le_cost A
  have hAt : A.time ≤ A.cost := by unfold Machine.cost; omega
  have hd' : (I.andThenLin (P.M (postLen pG A))).descLen ≤ 498960 * P.D * inlFactor K b * A.cost := by
    calc _ ≤ 498960 * I.cost * (P.M (postLen pG A)).descLen := hd
      _ ≤ 498960 * (inlFactor K b * A.cost) * P.D := by gcongr
      _ = _ := by ring
  have hPt' : (P.M (postLen pG A)).time ≤ P.c₁ * A.cost + P.c₀ + P.c₁ * (2 + 2 * stBound pG) := by
    have hPt2 : (P.M (postLen pG A)).time ≤ P.c₁ * (A.time + 2 + 2 * stBound pG) + P.c₀ := hPt
    have : P.c₁ * (A.time + 2 + 2 * stBound pG) ≤ P.c₁ * A.cost + P.c₁ * (2 + 2 * stBound pG) := by
      rw [show A.time + 2 + 2 * stBound pG = A.time + (2 + 2 * stBound pG) by ring, mul_add]
      gcongr
    omega
  have hc : (10 + P.c₀ + P.c₁ * (2 + 2 * stBound pG)) ≤
      (10 + P.c₀ + P.c₁ * (2 + 2 * stBound pG)) * A.cost := Nat.le_mul_of_pos_right _ hA1
  have hcost : (red K P b A).cost =
      (I.andThenLin (P.M (postLen pG A))).time + (I.andThenLin (P.M (postLen pG A))).descLen := rfl
  have hIt' : 11 * I.time ≤ 11 * inlFactor K b * A.cost := by
    have := hIt.trans hIc
    calc 11 * I.time ≤ 11 * (inlFactor K b * A.cost) := by omega
      _ = _ := by ring
  rw [hcost]
  have e : redFactor K P b * A.cost = 498960 * P.D * inlFactor K b * A.cost +
      11 * inlFactor K b * A.cost + P.c₁ * A.cost +
      (10 + P.c₀ + P.c₁ * (2 + 2 * stBound pG)) * A.cost := by
    unfold redFactor; ring
  rw [e]
  omega

/-! ### Theorem 3.1 with explicit reductions -/

/-- **Theorem 3.1 (Boneh–Shoup), with the explicit reduction machines.** A stream implementation of
a well-formed PRG that is secure with `λ'` bits is semantically secure with `λ` bits, whenever
`2^(λ + 2) · (redFactor K P false + redFactor K P true) ≤ 2^λ'`. -/
theorem semanticallySecure_of_kits (p : Cipher.Params) (pG : PRG.Params) (g : Impl PRG.sig)
    (impl : Impl Cipher.sig) (h : IsStreamImpl p pG g impl) (hWF : PRG.WellFormed pG g)
    (hSec : PRG.Secure pG g) (hkey : p.keyLen = pG.seedLen)
    (hmsg : ∀ m, Cipher.IsMsg p m → m.length ≤ pG.outLen) {m : ℕ} (K : HandlerKit p pG m)
    (P : PostKit)
    (hF : 2 ^ (p.secBits + 2) * (redFactor K P false + redFactor K P true) ≤ 2 ^ pG.secBits) :
    Cipher.SemanticallySecure p impl := by
  refine semanticallySecure_of_reduction p pG g impl h hWF hSec hkey hmsg _ hF fun A =>
    ⟨fun b => red K P b A, fun b => reductionLaw_red K P hmsg b A, fun b => ?_⟩
  refine (cost_red_le K P b A).trans (Nat.mul_le_mul_right _ ?_)
  cases b <;> omega

end StreamCipher

end Foundations
