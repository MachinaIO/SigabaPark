import Definitions.Def_Foundations_HashSign_HPStages
import Definitions.Def_Foundations_HashSign_HHCost

/-!
# Hash-and-sign (Theorem 13.1): the post-processing machine of `B_H` (`HashSignH.PostSpec`)

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). For inputs of at most `k` bits, the machine

  `postM = U ⨟ A ⨟ ⟨H⟩ ⨟ Z`   (`Machine.andThenLin`, `⟨H⟩ = Carry.onFirst H F`)

(stages: `Def_Foundations_HashSign_HPStages`) maps `pairOut o (encH st)` to
`postF Λ log o` (`run_postM`): `U` undoes the pairing, `A` parses the state and the first component
`m` of `o` and prepares the input `(pwH, Λ, m)` of `H`, `⟨H⟩` computes `h = H(Λ, m)` (a point mass:
`H` is deterministic, `HashSign.hash_eq`), and `Z` scans the log for the first entry `(mᵢ, hᵢ)`
with `hᵢ = h` and `mᵢ ≠ m` (the entries of a reachable log are messages, so the test `mᵢ ∈ M'` of
`postF` always holds).

The bounds: `W = Nb 0 pS₀ pH s hI + k + 2` (`pS₀` a fixed signature parameter: `Pre` and `Post`
do not use `S`; the glue bound `Nb` only needs to dominate the clocks of `P` and `H` and the
message lengths of `H`), `F = 16 W`. Cost: `cost postM ≤ postK · ((cost s + cost hI)(k + 1))^28`
(`cost_postM_le`). Main result: `postSpec : PostSpec pH (postK pH) 28`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignHQ

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.HashSignLoops Foundations.HashSignM
  Foundations.HashSignH SigabaNeo.Inline Foundations.HashSignHH

/-- A fixed signature parameter (for the glue bound). -/
def pS0 : Signature.Params := ⟨0, ∅⟩

section Mach

variable (pH : CRHash.Params) (s : Impl Signature.sig) (hI : Impl CRHash.sig) (k : ℕ)

/-- The word bound. -/
def WQ : ℕ := Nb 0 pS0 pH s hI + k + 2

/-- The frame bound. -/
def FQ : ℕ := 16 * WQ pH s hI k

/-- Stage `U`. -/
noncomputable def machU : Machine :=
  SchnorrM.machB 0 (progU k) ElG.coreT (Prog.nop 1) (FQ pH s hI k)

/-- Stage `A`. -/
noncomputable def machAQ : Machine :=
  SchnorrM.machB 0 (setupAQ (WQ pH s hI k)) ElG.coreT
    (postAQ (pwH pH) (WQ pH s hI k) (FQ pH s hI k)) (FQ pH s hI k)

/-- Stage `Z`. -/
noncomputable def machZQ : Machine :=
  SchnorrM.machB 0 (setupZQ (WQ pH s hI k) (FQ pH s hI k) k) ElG.coreT (postZQ (WQ pH s hI k))
    (FQ pH s hI k)

/-- **The post-processing machine** for inputs of at most `k` bits. -/
noncomputable def postM : Machine :=
  (machU pH s hI k).andThenLin ((machAQ pH s hI k).andThenLin
    ((Carry.onFirst (hI.machine CRHash.Alg.hash) (FQ pH s hI k)).andThenLin (machZQ pH s hI k)))

end Mach

variable {pH : CRHash.Params} {s : Impl Signature.sig} {hI : Impl CRHash.sig}

theorem find?_congr {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (by simp),
      find?_congr p q l (fun b hb => h b (by simp [hb]))]

theorem fstOf_eq (o : List Bool) : fstOf o = (pairOf o).1 := by
  unfold fstOf pairOf
  cases decodeTuple 2 o <;> rfl

theorem length_le_encodeTuple (ws : List (List Bool)) : ws.length ≤ (encodeTuple ws).length := by
  induction ws with
  | nil => simp [encodeTuple_nil]
  | cons a l ih => rw [encodeTuple_cons, List.length_append, Prog.length_frame]; simp; omega

/-- **The law of the post-processing machine.** -/
theorem run_postM (k N : ℕ) (o : List Bool) (st : HSt) (hs : GoodH pH s hI N st)
    (hk : (pairOut o (encH st)).length ≤ k) :
    (postM pH s hI k).run (pairOut o (encH st)) = PMF.pure (postF pH hI st.lam st.log o) := by
  have hent := len_entry_lt (secBits := 0) (pS := pS0) hs
  have hpl : (pairOut o (encH st)).length = o.length + 2 + 2 * (encH st).length := by
    simp [pairOut, dbl, List.length_flatMap]; ring
  have hp := len_encH_parts st
  have hN := Nb_def (secBits := 0) (pS := pS0) (pH := pH) (s := s) (hI := hI)
  have hm := maxMsg_le_encF (pH := pH)
  have hpo := HashSignPre.length_pairOf_le o
  have hlogl : st.log.length ≤ (encLog st.log).length := by
    rw [encLog]; simpa using length_le_encodeTuple (st.log.map fun e => encodeTuple [e.1, e.2])
  set W := WQ pH s hI k with hW
  set F := FQ pH s hI k with hF
  have hWd : W = Nb 0 pS0 pH s hI + k + 2 := rfl
  have hFd : F = 16 * W := rfl
  rw [postM, Machine.run_andThenLin, machU, run_machB_zero (shapeU _) _ _ (by omega),
    out_U k o (encH st) hk, PMF.pure_bind, Machine.run_andThenLin, machAQ]
  have hencH : encH st = encodeTuple [[st.fl], st.lam, st.pk, st.sk, encLog st.log] := rfl
  rw [hencH, run_machB_zero (shapeAQ _ _ _) _ _ (by
      simp only [List.length_append, Prog.length_frame]; rw [← hencH]; omega),
    out_AQ (pwH pH) o [st.fl] st.lam st.pk st.sk (encLog st.log) W F (by omega)
      (by rw [← hencH]; omega) (by omega) (by omega), PMF.pure_bind,
    Machine.run_andThenLin, List.append_assoc, Carry.run_onFirst _ F _ _ (by
      simp only [List.length_append, Prog.length_frame, len_tuple3]; omega), PMF.bind_map]
  have hz : ∀ wH ∈ ((hI.machine CRHash.Alg.hash).run
      (encodeTuple [pwH pH, st.lam, (pairOf o).1])).support,
      ((machZQ pH s hI k).run ∘ fun w => MultiTapeTM.frame w ++
        (MultiTapeTM.frame (pairOf o).1 ++ MultiTapeTM.frame (encLog st.log))) wH =
        PMF.pure (scanOut (HashSign.hashFn pH hI st.lam (pairOf o).1) (pairOf o).1 st.log) := by
    intro wH hwH
    have hdec : StreamCipher.dec1 wH = HashSign.hashFn pH hI st.lam (pairOf o).1 := by
      have h1 := HashSign.hash_eq pH hI st.lam (pairOf o).1
      rw [CRHash.hash, Glue.out1_eq_map _ _ (by decide)] at h1
      have h2 : StreamCipher.dec1 wH ∈
          (PMF.pure (HashSign.hashFn pH hI st.lam (pairOf o).1)).support := by
        rw [← h1]; exact (PMF.mem_support_map_iff _ _ _).mpr ⟨wH, hwH, rfl⟩
      simpa using h2
    have hwl := length_le_time_of_mem _ _ _ hwH
    simp only [Function.comp_apply]
    rw [machZQ, ← List.append_assoc, run_machB_zero (shapeZQ _ _ _) _ _ (by
        simp only [List.length_append, Prog.length_frame]; omega)]
    congr 1
    rw [← hdec]
    exact out_ZQ wH (pairOf o).1 st.log W F k (by omega) (by omega) (by
      show (encLog st.log).length < F; omega) (by omega) (fun e he => (hent _ (List.mem_map.mpr
        ⟨e, he, rfl⟩)).trans_le (by omega))
  rw [Probability.PMF.bind_congr_on_support _ _ _ hz, PMF.bind_const]
  congr 1
  unfold scanOut postF
  rw [← fstOf_eq]
  have hc := find?_congr (fun e => decide (CRHash.IsMsg pH e.1 ∧
      e.2 = HashSign.hashFn pH hI st.lam (fstOf o) ∧ e.1 ≠ fstOf o))
    (fun e => decide (e.2 = HashSign.hashFn pH hI st.lam (fstOf o) ∧ e.1 ≠ fstOf o)) st.log
    (fun e he => by simp [(hs.2.1 e he).1])
  rw [hc]
  cases st.log.find? (fun e => decide (e.2 = HashSign.hashFn pH hI st.lam (fstOf o) ∧
    e.1 ≠ fstOf o)) <;> rfl

/-! ### The cost -/

/-- The size parameter. -/
def YQ (pH : CRHash.Params) (s : Impl Signature.sig) (hI : Impl CRHash.sig) (k : ℕ) : ℕ :=
  (k + 1) * (WQ pH s hI k + Signature.cost s + CRHash.cost hI)

/-- Three sequential compositions of four stages of costs `Y^4, Y^4, Y^2, Y^4`. -/
theorem chainCost4' (M₁ M₂ M₃ M₄ : Machine) (Y : ℕ) (h₁ : M₁.cost ≤ KM * Y ^ 4)
    (h₂ : M₂.cost ≤ KM * Y ^ 4) (h₃ : M₃.cost ≤ 15923000 * Y ^ 2) (h₄ : M₄.cost ≤ KM * Y ^ 4) :
    (M₁.andThenLin (M₂.andThenLin (M₃.andThenLin M₄))).cost ≤
      (500000 ^ 3 * KM ^ 3 * 15923000) * Y ^ 14 := by
  have c3 : (M₃.andThenLin M₄).cost ≤ 500000 * (15923000 * Y ^ 2) * (KM * Y ^ 4) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₃) h₄)
  have c2 : (M₂.andThenLin (M₃.andThenLin M₄)).cost ≤
      500000 * (KM * Y ^ 4) * (500000 * (15923000 * Y ^ 2) * (KM * Y ^ 4)) :=
    (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) c3)
  refine ((Machine.cost_andThenLin_le_mul _ _).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h₁) c2)).trans (le_of_eq ?_)
  ring

theorem cost_postM_Y (k : ℕ) :
    (postM pH s hI k).cost ≤ (500000 ^ 3 * KM ^ 3 * 15923000) * YQ pH s hI k ^ 14 := by
  have hNb := Nb_def (secBits := 0) (pS := pS0) (pH := pH) (s := s) (hI := hI)
  set W := WQ pH s hI k with hW
  set F := FQ pH s hI k with hF
  set Y := YQ pH s hI k with hYd
  have hWd : W = Nb 0 pS0 pH s hI + k + 2 := rfl
  have hFd : F = 16 * W := rfl
  have hWY : W + Signature.cost s + CRHash.cost hI ≤ Y := by rw [hYd, YQ, ← hW]; nlinarith
  have hkW : k * W ≤ Y := by rw [hYd, YQ, ← hW]; nlinarith
  have hkY : k ≤ Y := by rw [hYd, YQ, ← hW]; nlinarith
  have hY1 : 1 ≤ Y := by omega
  have hH : (hI.machine CRHash.Alg.hash).cost ≤ Y := by
    have : (hI.machine CRHash.Alg.hash).cost ≤ CRHash.cost hI := by
      unfold CRHash.cost Machine.cost; omega
    omega
  unfold postM machU machAQ machZQ
  rw [← hW, ← hF]
  clear_value Y F W
  refine chainCost4' _ _ _ _ _
    (machCost (shapeU _) size_coreT _ _ hY1 ?_ ?_ (by omega))
    (machCost (shapeAQ _ _ _) size_coreT _ _ hY1 ?_ ?_ (by omega))
    (onFirstCost _ _ _ hY1 hH (by omega))
    (machCost (shapeZQ _ _ _) size_coreT _ _ hY1 ?_ ?_ (by omega))
  · simp only [progU, pcount, pcount_revN, pcount_ddN, pcount_frmN]; omega
  · simp only [pcount, Prog.nop]; omega
  · simp only [setupAQ, setupZG, pcount, pcount_rdN, EtMM.pcount_pairP, Prog.nop]; omega
  · simp only [postAQ, pcount, pcount_frmN, DHM.pcount_emitW, Prog.length_frame]
    generalize (pwH pH).length = a1 at *
    omega
  · simp only [setupZQ, setupZ, pcount, pcount_rdN, pcount_dec1P, pcount_scanN]
    have e : k * (24 * W + 22) = 24 * (k * W) + 22 * k := by ring
    omega
  · simp only [postZQ, pcount, pcount_frmN, Prog.nop]; omega

/-- The constant of the bound on the size parameter. -/
def postK0 (pH : CRHash.Params) : ℕ := Pp 0 pS0 pH + 6

theorem YQ_le (k : ℕ) :
    YQ pH s hI k ≤ postK0 pH * ((Signature.cost s + CRHash.cost hI) * (k + 1)) ^ 2 := by
  have hc := cost_pos' s hI
  have hX := X_le (secBits := 0) (pS := pS0) (pH := pH) (s := s) (hI := hI)
  unfold HashSignM.X at hX
  unfold YQ WQ postK0
  rw [add_assoc (Nb 0 pS0 pH s hI + k + 2)]
  generalize Signature.cost s + CRHash.cost hI = c at *
  generalize Nb 0 pS0 pH s hI = nb at *
  generalize Pp 0 pS0 pH = p at *
  have h2 : k + 1 ≤ c * (k + 1) := Nat.le_mul_of_pos_left _ hc
  have h1 : nb + k + 2 + c ≤ (p + 6) * (c * (k + 1)) := by
    have : c ≤ c * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have : (p + 3) * c ≤ (p + 3) * (c * (k + 1)) := Nat.mul_le_mul_left _ this
    nlinarith
  generalize c * (k + 1) = z at *
  calc (k + 1) * (nb + k + 2 + c) ≤ z * ((p + 6) * z) := Nat.mul_le_mul h2 h1
    _ = (p + 6) * z ^ 2 := by ring

/-- The constant of the cost bound. -/
def postK (pH : CRHash.Params) : ℕ := (500000 ^ 3 * KM ^ 3 * 15923000) * postK0 pH ^ 14

/-- **The cost of the post-processing machine.** -/
theorem cost_postM_le (k : ℕ) :
    (postM pH s hI k).cost ≤ postK pH * ((Signature.cost s + CRHash.cost hI) * (k + 1)) ^ 28 := by
  have h1 := cost_postM_Y (pH := pH) (s := s) (hI := hI) k
  have h3 := Nat.pow_le_pow_left (YQ_le (pH := pH) (s := s) (hI := hI) k) 14
  generalize (Signature.cost s + CRHash.cost hI) * (k + 1) = z at *
  calc (postM pH s hI k).cost ≤ (500000 ^ 3 * KM ^ 3 * 15923000) * YQ pH s hI k ^ 14 := h1
    _ ≤ (500000 ^ 3 * KM ^ 3 * 15923000) * (postK0 pH * z ^ 2) ^ 14 := Nat.mul_le_mul_left _ h3
    _ = postK pH * z ^ 28 := by unfold postK; rw [mul_pow, ← pow_mul]; ring

/-- **The post-processing machines** (`PostSpec`). -/
theorem postSpec (pH : CRHash.Params) : PostSpec pH (postK pH) 28 :=
  fun s hI k => ⟨postM pH s hI k, fun N o st hs hk => run_postM k N o st hs hk, cost_postM_le k⟩

end Foundations.HashSignHQ
