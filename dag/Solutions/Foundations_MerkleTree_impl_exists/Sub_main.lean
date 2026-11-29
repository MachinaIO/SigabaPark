import Definitions.Def_Foundations_MerkleTree_Wrapper

open SigabaNeo Foundations Foundations.MerkleTree

/-- A deterministic table machine: on the encodings of the finitely many points of `S` it outputs
`F`, and `b` on every other word. -/
private theorem table {α : Type} (enc : α → List Bool) (hinj : Function.Injective enc)
    (S : Set α) (hS : S.Finite) (F : α → List Bool) (b : List Bool) :
    ∃ M : Machine, M.Deterministic ∧ (∀ a ∈ S, M.run (enc a) = PMF.pure (F a)) ∧
      ∀ a, a ∉ S → M.run (enc a) = PMF.pure b := by
  classical
  let g : List Bool → List Bool := fun y => if h : ∃ a ∈ S, enc a = y then F h.choose else b
  have hg : ∃ b', {y | g y ≠ b'}.Finite := by
    refine ⟨b, (hS.image enc).subset ?_⟩
    intro y hy
    simp only [Set.mem_ofPred_eq, g] at hy
    split_ifs at hy with h
    · obtain ⟨a, ha, rfl⟩ := h
      exact ⟨a, ha, rfl⟩
    · exact absurd rfl hy
  obtain ⟨M, hdet, hM⟩ := Machine.exists_of_almostConst
    (encIn := Function.Embedding.refl _) (encOut := Function.Embedding.refl _) hg
  simp only [Function.Embedding.refl_apply] at hM
  refine ⟨M, hdet, fun a ha => ?_, fun a ha => ?_⟩
  · rw [hM]
    have h : ∃ a' ∈ S, enc a' = enc a := ⟨a, ha, rfl⟩
    simp only [g, dif_pos h]
    rw [hinj h.choose_spec.2]
  · rw [hM]
    have h : ¬ ∃ a' ∈ S, enc a' = enc a := fun ⟨a', ha', he⟩ => ha (hinj he ▸ ha')
    simp only [g, dif_neg h]

private theorem fin_le (n : ℕ) : {w : List Bool | w.length ≤ n}.Finite :=
  List.finite_length_le Bool n

private theorem ads_outputs_length (a : ADS.Alg) : (ADS.sig a).outputs.length = 1 := by
  unfold ADS.sig; split_ifs <;> rfl

private theorem decode_one (w : List Bool) : decodeTuple 1 (encodeTuple [w]) = [w] := by
  have h := decodeTuple_encodeTuple [w]
  simpa using h

theorem solution (q : MerkleTree.Params) (k secBits : ℕ)
    (implh : Impl CRHash.sig) (f : List Bool → List Bool → List Bool)
    (hc : MerkleTree.CompressesBy q k implh f) :
    ∃ implADS : Impl ADS.sig, MerkleTree.IsMT q k secBits implh implADS f := by
  classical
  set pw := ADS.paramsWord (adsParams q secBits) with hpw
  set TT := MerkleDamgard.setupTime implh with hTT
  set BT := 2 ^ q.depth * (2 * q.itemLen + 1) with hBT
  set BP := q.depth * (2 * q.digestLen + 1) with hBP
  let dec : List Bool → List (List Bool) := fun Tw => (decodeArgs (2 ^ q.depth) Tw).getD []
  -- the parameter rewriting
  obtain ⟨Mc, -, hMc, -⟩ := table (α := Unit) (fun _ => encodeTuple [pw]) (fun _ _ _ => rfl)
    Set.univ Set.finite_univ (fun _ => encodeTuple [CRHash.paramsWord (hParams q k)]) []
  -- the hash
  obtain ⟨MH, hdH, hMH, -⟩ := table (α := List Bool × List Bool)
    (fun p => encodeTuple [pw, p.1, p.2])
    (fun p p' h => by
      have := encodeTuple_injective h
      simp only [List.cons.injEq, and_true, true_and] at this
      exact Prod.ext this.1 this.2)
    ({w | w.length ≤ TT} ×ˢ {w | w.length ≤ BT}) ((fin_le TT).prod (fin_le BT))
    (fun p => encodeTuple [root (f p.1) q.depth (dec p.2)]) []
  -- the prover
  obtain ⟨MP, hdP, hMP, -⟩ := table (α := List Bool × List Bool × List Bool × List Bool)
    (fun p => encodeTuple [pw, p.1, p.2.1, p.2.2.1, p.2.2.2])
    (fun p p' h => by
      have := encodeTuple_injective h
      simp only [List.cons.injEq, and_true, true_and] at this
      exact Prod.ext this.1 (Prod.ext this.2.1 (Prod.ext this.2.2.1 this.2.2.2)))
    ({w | w.length ≤ TT} ×ˢ {w | w.length ≤ 2 ^ q.depth} ×ˢ {w | w.length ≤ q.itemLen} ×ˢ
      {w | w.length ≤ BT})
    ((fin_le _).prod ((fin_le _).prod ((fin_le _).prod (fin_le _))))
    (fun p => encodeTuple [encodeTuple (path (f p.1) q.depth (dec p.2.2.2) (p.2.1.length - 1))])
    []
  -- the verifier
  obtain ⟨MV, hdV, hMV, hMV'⟩ :=
    table (α := List Bool × List Bool × List Bool × List Bool × List Bool)
    (fun p => encodeTuple [pw, p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2])
    (fun p p' h => by
      have := encodeTuple_injective h
      simp only [List.cons.injEq, and_true, true_and] at this
      exact Prod.ext this.1 (Prod.ext this.2.1 (Prod.ext this.2.2.1
        (Prod.ext this.2.2.2.1 this.2.2.2.2))))
    ({w | w.length ≤ TT} ×ˢ {w | w.length ≤ 2 ^ q.depth} ×ˢ {w | w.length ≤ q.itemLen} ×ˢ
      {w | w.length ≤ q.digestLen} ×ˢ {w | w.length ≤ BP})
    ((fin_le _).prod ((fin_le _).prod ((fin_le _).prod ((fin_le _).prod (fin_le _)))))
    (fun p => encodeTuple [encBit (verifyB q (f p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)])
    (encodeTuple [encBit false])
  let implADS : Impl ADS.sig :=
    { machine := fun a =>
        if a = ADS.Alg.setup then Mc.andThenLin (implh.machine CRHash.Alg.setup)
        else if a = ADS.Alg.hash then MH else if a = ADS.Alg.prove then MP else MV
      deterministic := fun a ha => by
        by_cases h0 : a = ADS.Alg.setup
        · subst h0; exact absurd ha (by decide)
        · simp only [h0, ite_false]
          split_ifs
          · exact hdH
          · exact hdP
          · exact hdV }
  have hm0 : implADS.machine ADS.Alg.setup = Mc.andThenLin (implh.machine CRHash.Alg.setup) := by
    simp [implADS]
  have hm1 : implADS.machine ADS.Alg.hash = MH := by
    simp [implADS, ADS.Alg.hash, ADS.Alg.setup]
  have hm2 : implADS.machine ADS.Alg.prove = MP := by
    simp [implADS, ADS.Alg.hash, ADS.Alg.setup, ADS.Alg.prove]
  have hm3 : implADS.machine ADS.Alg.verify = MV := by
    simp [implADS, ADS.Alg.hash, ADS.Alg.setup, ADS.Alg.prove, ADS.Alg.verify]
  have hdec : ∀ T : List (List Bool), T.length = 2 ^ q.depth → dec (encodeTuple T) = T := by
    intro T hT
    have h := decodeArgs_encodeTuple T
    rw [hT] at h
    simp only [dec, h, Option.getD_some]
  have hlenT : ∀ T : List (List Bool), ADS.IsDataSet (adsParams q secBits) T →
      (encodeTuple T).length = BT := by
    intro T hT
    rw [length_encodeTuple_eq T q.itemLen (fun x hx => by
      simpa [ADS.IsItem, adsParams] using hT.2 x hx)]
    simp [hBT, show T.length = 2 ^ q.depth by simpa [adsParams] using hT.1]
  refine ⟨implADS, hc, ?_, ?_, ?_⟩
  · simp only [ADS.setup, CRHash.setup, out1, Impl.run]
    rw [hm0, Machine.run_andThenLin]
    have := hMc () (Set.mem_univ _)
    simp only [hpw] at this
    rw [show ADS.paramsWord (adsParams q secBits) = pw from rfl] at *
    rw [show encodeTuple (pw :: []) = encodeTuple [pw] from rfl, this, PMF.pure_bind]
    rfl
  · intro Λ hΛ T hT
    have hΛT : Λ.length ≤ TT := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
    have hTl : T.length = 2 ^ q.depth := by simpa [adsParams] using hT.1
    refine ⟨?_, ?_⟩
    · simp only [ADS.hash, out1, Impl.run]
      rw [hm1, ads_outputs_length]
      have := hMH (Λ, encodeTuple T) ⟨hΛT, (hlenT T hT).le⟩
      simp only at this
      rw [show encodeTuple (ADS.paramsWord (adsParams q secBits) :: [Λ, encodeTuple T]) =
        encodeTuple [pw, Λ, encodeTuple T] from rfl, this, hdec T hTl, PMF.pure_map,
        PMF.pure_map, decode_one]
      rfl
    · intro i hi1 hi2
      have hx : (T.getD (i - 1) []).length ≤ q.itemLen := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact le_of_eq (by simpa [ADS.IsItem, adsParams] using hT.2 _ (List.getElem_mem _))
      simp only [ADS.prove, out1, Impl.run]
      rw [hm2, ads_outputs_length]
      have := hMP (Λ, unary i, T.getD (i - 1) [], encodeTuple T)
        ⟨hΛT, by simpa [unary] using hi2, hx, (hlenT T hT).le⟩
      simp only at this
      rw [show encodeTuple (ADS.paramsWord (adsParams q secBits) ::
          [Λ, unary i, T.getD (i - 1) [], encodeTuple T]) =
        encodeTuple [pw, Λ, unary i, T.getD (i - 1) [], encodeTuple T] from rfl, this,
        hdec T hTl, PMF.pure_map, PMF.pure_map, decode_one]
      simp [unary]
  · intro Λ hΛ iw x y π
    have hΛT : Λ.length ≤ TT := MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ
    simp only [ADS.verify, out1, Impl.run]
    rw [hm3, ads_outputs_length]
    rw [show encodeTuple (ADS.paramsWord (adsParams q secBits) :: [Λ, iw, x, y, π]) =
      encodeTuple [pw, Λ, iw, x, y, π] from rfl]
    by_cases hS : (Λ, iw, x, y, π) ∈ ({w : List Bool | w.length ≤ TT} ×ˢ
        {w : List Bool | w.length ≤ 2 ^ q.depth} ×ˢ {w : List Bool | w.length ≤ q.itemLen} ×ˢ
        {w : List Bool | w.length ≤ q.digestLen} ×ˢ {w : List Bool | w.length ≤ BP})
    · have := hMV _ hS
      simp only at this
      rw [this, PMF.pure_map, PMF.pure_map, decode_one, PMF.pure_map]
      congr 1
      cases verifyB q (f Λ) iw x y π <;> decide
    · have := hMV' _ hS
      simp only at this
      rw [this, PMF.pure_map, PMF.pure_map, decode_one, PMF.pure_map]
      congr 1
      -- an accepted input lies in the table
      have hfalse : verifyB q (f Λ) iw x y π = false := by
        by_contra hv
        rw [Bool.not_eq_false] at hv
        apply hS
        unfold verifyB at hv
        split at hv
        · next ss hd =>
          simp only [decide_eq_true_eq] at hv
          obtain ⟨⟨-, -, hi⟩, hx, hy, hs, -⟩ := hv
          have hp := length_of_decodeArgs hd
          have hl := length_encodeTuple_eq ss q.digestLen hs
          rw [hp.2, hp.1] at hl
          simp only [Set.mem_prod, Set.mem_setOf_eq]
          exact ⟨hΛT, hi, hx.le, hy.le, by rw [hl]⟩
        · simp at hv
      rw [hfalse]
      decide
