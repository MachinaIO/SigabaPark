import Definitions.Def_Foundations_MerkleDamgard_QCost

/-!
# An explicit bound on the cost factor of the wrapper of Theorem 8.3

The wrapper `wrapper q k λ implh Q A = Carry.carry prepM A Q n`
(`Def_Foundations_MerkleDamgard_Wrapper`) has the cost factor
`wrapFactor = 250000000000 · cost prepM · cost Q · (4 n + 15921400)`, where `prepM` is the compiled
preparation `wrapProg` (an `XProg 8` with three frame writers `XProg.frameApP`, each a loop) on
inputs of at most `prepBound T` bits, and `n = carryBound λ T`, `T = setupTime implh`.

* `xubp_xloop`: a uniform bound for a framed loop whose body lengthens the tapes by at most `g`
  bits per round (the `XProg` analogue of `Prog.ubp_loop`);
* `p2_frameApP`, `p2_snocW`, **`p2_wrapProg`**: `wrapProg` has a quadratic clock (`P2`);
* `cost_prepM_le`: `cost prepM ≤ C · c²`, `c = CRHash.cost implh`;
* **`wrapFactor_le`**: for the explicit post-processing `postQ` of
  `Def_Foundations_MerkleDamgard_QPost`, `wrapFactor q k λ implh (postQ q k implh) ≤ W · c^16`,
  with `W` depending only on `q, k, λ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleDamgard.MDQ

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.Glue

/-! ### Loops of framed programs -/

/-- **A framed loop whose body lengthens the tapes by at most `g` bits per round.** -/
theorem xubp_xloop {k : ℕ} (i : Fin k) (body : XProg k) (g : ℕ) (Tb : ℕ → ℕ)
    (hb : ∀ M', Kit.XUBP body M' (Tb M') (M' + g)) (M : ℕ) :
    Kit.XUBP (.loop i body) M (M * (2 * (M + g * M) + 3 + Tb (M + g * M) + 1) + 2)
      (M + g * M) := by
  intro ℓ hℓ
  have hit : ∀ j t, ((XProg.loopStepT i body)^[j] ℓ) t ≤ M + g * j := by
    intro j
    induction j with
    | zero => intro t; simpa using hℓ t
    | succ j ih =>
      intro t
      rw [Function.iterate_succ_apply']
      have h := ((hb (M + g * j)) (tailB i ((XProg.loopStepT i body)^[j] ℓ))
        (fun u => (tailB_le i _ u).trans (ih u))).2 t
      show XProg.lenBoundT body _ t ≤ _
      rw [Nat.mul_succ]; omega
  have hiM : ℓ i ≤ M := hℓ i
  refine ⟨?_, fun t => ?_⟩
  · refine (XProg.timeBoundT_loop_le i body ℓ (R := 2 * (M + g * M) + 3 + Tb (M + g * M))
      fun j hj => ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hiM) 2)
    have hle : ∀ u, ((XProg.loopStepT i body)^[j] ℓ) u ≤ M + g * M := fun u =>
      (hit j u).trans (by have := Nat.mul_le_mul_left g (show j ≤ M by omega); omega)
    show 2 * supB _ + 3 + XProg.timeBoundT body _ ≤ _
    have h1 := Prog.supB_le_of' hle
    have h2 := ((hb (M + g * M)) (tailB i ((XProg.loopStepT i body)^[j] ℓ))
      (fun u => (tailB_le i _ u).trans (hle u))).1
    omega
  · show iterSupT _ (ℓ i) ℓ t ≤ _
    refine iterSupT_le (ℓ' := fun _ => M + g * M) (fun j hj u => (hit j u).trans ?_) t
    have := Nat.mul_le_mul_left g (hj.trans hiM)
    show M + g * j ≤ M + g * M
    omega

theorem xubp_prim {k : ℕ} (p : Prim k) (M : ℕ) :
    Kit.XUBP (.prog (.prim p)) M (2 * (M + 1) + 3) (M + 1) :=
  Kit.xubp_prog (Prog.ubp_prim p M)

/-- **The frame writer has a quadratic clock.** -/
theorem p2_frameApP {k : ℕ} (r a S c : Fin k) : ∃ A B, P2 (XProg.frameApP r a S c) A B := by
  have hb : ∀ M', Kit.XUBP (XProg.seq (.prog (.prim (.snoc r true)))
      (XProg.seq (.prog (.prim (.snocHead r S))) (.prog (.prim (.tail S))))) M'
      (6 * M' + 30) (M' + 3) := fun M' =>
    ((xubp_prim _ M').seq ((xubp_prim _ (M' + 1)).seq (xubp_prim _ (M' + 1 + 1)))).mono
      (by omega) (by omega)
  have hL : P2 (XProg.loop c (XProg.seq (.prog (.prim (.snoc r true)))
      (XProg.seq (.prog (.prim (.snocHead r S))) (.prog (.prim (.tail S)))))) 40 4 := by
    intro M
    refine (xubp_xloop c _ 3 (fun M' => 6 * M' + 30) hb M).mono ?_ (by nlinarith)
    nlinarith
  exact ⟨_, _, (p2_prim (.copy S a)).seq (((p2_prim (.copy c a)).seq hL).seq
    ((p2_prim (.snoc r false)).seq (p2_prim (.clear S))))⟩

theorem p2_snocW {k : ℕ} (o : Fin k) : ∀ w, ∃ A B, P2 (StreamCipher.snocW o w) A B
  | [] => ⟨_, _, p2_prim _⟩
  | _ :: w => by
    obtain ⟨A, B, h⟩ := p2_snocW o w
    exact ⟨_, _, (p2_prim _).seq h⟩

/-- **The preparation of the wrapper has a quadratic clock.** -/
theorem p2_wrapProg (pwMD : List Bool) : ∃ A B, P2 (wrapProg pwMD) A B := by
  obtain ⟨A1, B1, h1⟩ := p2_snocW (3 : Fin 8) (MultiTapeTM.frame pwMD)
  obtain ⟨A2, B2, h2⟩ := p2_frameApP (3 : Fin 8) 2 7 5
  obtain ⟨A3, B3, h3⟩ := p2_frameApP (4 : Fin 8) 3 7 5
  obtain ⟨A4, B4, h4⟩ := p2_frameApP (4 : Fin 8) 2 7 5
  exact ⟨_, _, (P2.frame wA p2_unfrP (by norm_num)).seq ((P2.frame wL p2_unfrP (by norm_num)).seq
    (h1.seq (h2.seq (h3.seq h4))))⟩

/-! ### The preparation and the cost factor -/

variable (q : Params) (k secBits : ℕ)

theorem prepBound_eq (T : ℕ) : prepBound q k T = prepBound q k 0 + 2 * T := by
  unfold prepBound; ring

theorem carryBound_eq (T : ℕ) : carryBound q secBits T = carryBound q secBits 0 + 6 * T := by
  unfold carryBound; ring

/-- **The preparation costs at most `C · c²`** for system parameters of at most `c` bits. -/
theorem cost_prepM_le : ∃ C : ℕ, ∀ T c : ℕ, 1 ≤ c → T ≤ c →
    (prepM q k secBits T).cost ≤ C * c ^ 2 := by
  obtain ⟨A, B, h⟩ := p2_wrapProg (mdPw q secBits)
  set κ := prepBound q k 0 + 4
  refine ⟨4 * ((A + 2 * B + 4) * κ ^ 2 +
    (XProg.toMachineT (wrapProg (mdPw q secBits)) 0 4 0).descLen), fun T c hc1 hTc => ?_⟩
  have hc := cost_toMachineT_le h 0 4 (prepBound q k T) κ c (by
    have := prepBound_eq q k T
    have e : κ * (c + 1) = κ * c + κ := by ring
    have : 4 * c ≤ κ * c := Nat.mul_le_mul_right _ (by simp only [κ]; omega)
    simp only [κ] at e this ⊢; omega)
  have e : (c + 1) ^ 2 ≤ 4 * c ^ 2 := by nlinarith
  calc (prepM q k secBits T).cost ≤ _ := hc
    _ ≤ _ * (4 * c ^ 2) := Nat.mul_le_mul_left _ e
    _ = _ := by ring

/-- **The cost factor of the wrapper around the explicit post-processing is at most
`W · c^16`**, `c = CRHash.cost implh`, `W` depending only on `q, k, λ`. -/
theorem wrapFactor_le : ∃ W : ℕ, ∀ implh : Impl CRHash.sig,
    wrapFactor q k secBits implh (postQ q k implh) ≤ W * CRHash.cost implh ^ 16 := by
  obtain ⟨CP, hCP⟩ := cost_prepM_le q k secBits
  obtain ⟨CQ, hCQ⟩ := cost_postQ_le q k
  set F := 4 * carryBound q secBits 0 + 15921400 + 24
  refine ⟨250000000000 * CP * CQ * F, fun implh => ?_⟩
  set S := implh.machine CRHash.Alg.setup
  set Mh := implh.machine CRHash.Alg.hash
  set c := CRHash.cost implh
  set T := setupTime implh
  have hc : c = S.time + Mh.time + (S.descLen + Mh.descLen) := rfl
  have hT : T = S.time := rfl
  have hc1 : 1 ≤ c := le_trans Mh.one_le_cost (by unfold Machine.cost; omega)
  have hTc : T ≤ c := by omega
  have h1 := hCP T c hc1 hTc
  have h2 := hCQ implh
  have h3 : Carry.onFirstFactor (carryBound q secBits T) ≤ F * c := by
    unfold Carry.onFirstFactor
    rw [carryBound_eq]
    have : 4 * carryBound q secBits 0 + 15921400 ≤ (4 * carryBound q secBits 0 + 15921400) * c :=
      Nat.le_mul_of_pos_right _ hc1
    simp only [F]
    nlinarith
  unfold wrapFactor Carry.carryFactor
  calc 250000000000 * (prepM q k secBits T).cost * (postQ q k implh).cost *
        Carry.onFirstFactor (carryBound q secBits T)
      ≤ 250000000000 * (CP * c ^ 2) * (CQ * c ^ 13) * (F * c) := by gcongr
    _ = _ := by ring

end Foundations.MerkleDamgard.MDQ
