import Definitions.Def_Foundations_MerkleDamgard_Wrapper

open SigabaNeo Foundations Foundations.MerkleDamgard

theorem solution (q : MerkleDamgard.Params) (_hq : q.Valid)
    (k secBits : ℕ) (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (hc : MerkleDamgard.CompressesBy q k implh f)
    (_hwd : CRHash.WellDefined (MerkleDamgard.hParams q k) implh) :
    ∃ implMD : Impl CRHash.sig, MerkleDamgard.IsMD q k secBits implh implMD f := by
  classical
  set pwMD := CRHash.paramsWord (mdParams q secBits) with hpwMD
  set T := setupTime implh with hTdef
  -- the parameter rewriting `encodeTuple [pw_MD] ↦ encodeTuple [pw_h]`
  let gc : List Bool → List Bool := fun y =>
    if y = encodeTuple [pwMD] then encodeTuple [CRHash.paramsWord (hParams q k)] else []
  have hgc : ∃ b, {y | gc y ≠ b}.Finite := by
    refine ⟨[], (Set.finite_singleton (encodeTuple [pwMD])).subset ?_⟩
    intro y hy
    simp only [Set.mem_ofPred_eq, gc] at hy
    split_ifs at hy with h
    · exact h
    · exact absurd rfl hy
  obtain ⟨Mc, -, hMc⟩ := Machine.exists_of_almostConst
    (encIn := Function.Embedding.refl _) (encOut := Function.Embedding.refl _) hgc
  -- the hash on the finitely many inputs that matter: `|Λ| ≤ setupTime implh`, `|M| ≤ L`
  let gh : List Bool → List Bool := fun y =>
    if h : ∃ p : List Bool × List Bool, y = encodeTuple [pwMD, p.1, p.2] ∧ p.1.length ≤ T ∧
        p.2.length ≤ q.maxLen then
      encodeTuple [mdHash q (f h.choose.1) h.choose.2] else []
  have hgh : ∃ b, {y | gh y ≠ b}.Finite := by
    refine ⟨[], (List.finite_length_le Bool (2 * pwMD.length + 2 * T + 2 * q.maxLen + 3)).subset ?_⟩
    intro y hy
    simp only [Set.mem_ofPred_eq, gh] at hy ⊢
    split_ifs at hy with h
    · obtain ⟨hy1, hy2, hy3⟩ := h.choose_spec
      rw [hy1, StreamCipher.length_encodeTuple_three]
      omega
    · exact absurd rfl hy
  obtain ⟨Mh, hdet, hMh⟩ := Machine.exists_of_almostConst
    (encIn := Function.Embedding.refl _) (encOut := Function.Embedding.refl _) hgh
  simp only [Function.Embedding.refl_apply] at hMc hMh
  let implMD : Impl CRHash.sig :=
    { machine := fun a => if a = CRHash.Alg.setup then Mc.andThenLin (implh.machine CRHash.Alg.setup)
        else Mh
      deterministic := fun a ha => by
        by_cases h : a = CRHash.Alg.setup
        · subst h; exact absurd ha (by decide)
        · simp only [h, ite_false]; exact hdet }
  have hm0 : implMD.machine CRHash.Alg.setup = Mc.andThenLin (implh.machine CRHash.Alg.setup) := by
    simp [implMD]
  have hm1 : implMD.machine CRHash.Alg.hash = Mh := by
    simp [implMD, CRHash.Alg.hash, CRHash.Alg.setup]
  refine ⟨implMD, hc, ?_, ?_⟩
  · simp only [CRHash.setup, out1, Impl.run]
    rw [hm0, Machine.run_andThenLin, hMc]
    simp only [gc, hpwMD, ite_true, PMF.pure_bind]
  · intro Λ hΛ M hM
    have hT := length_le_of_mem_setup _ implh Λ hΛ
    simp only [CRHash.hash, out1, Impl.run]
    rw [hm1]
    have e : gh (encodeTuple [pwMD, Λ, M]) = encodeTuple [mdHash q (f Λ) M] := by
      simp only [gh]
      split_ifs with h
      · obtain ⟨hy1, -, -⟩ := h.choose_spec
        have e1 := decodeTuple_encodeTuple [pwMD, Λ, M]
        have e2 := decodeTuple_encodeTuple [pwMD, h.choose.1, h.choose.2]
        simp only [List.length_cons, List.length_nil] at e1 e2
        rw [hy1, e2] at e1
        simp only [List.cons.injEq, true_and, and_true] at e1
        rw [e1.1, e1.2]
      · exact absurd ⟨(Λ, M), rfl, hT, hM⟩ h
    rw [hMh, e, PMF.pure_map, PMF.pure_map, crhash_outputs_length]
    have hdec := decodeTuple_encodeTuple [mdHash q (f Λ) M]
    simp only [List.length_cons, List.length_nil] at hdec
    rw [hdec]
    rfl
