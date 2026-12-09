import Definitions.Def_Foundations_MerkleTree_DecodeP
/-! # Merkle collision extraction with explicit front and back tape programs -/
namespace Foundations.MerkleTree.MTP
open SigabaNeo SigabaNeo.Tape Cslib Turing MerkleDamgard.MDL MTS MTL MTQ GGMHM GlueP

theorem det_fin2MP (n r : ℕ) : (fin2MP n r).Deterministic := by
  apply Kit.deterministic_machineC (.prog (parseP [1,2,3,4] (diffCore n r) (n+1)))
  change (parseP [1,2,3,4] (diffCore n r) (n+1)).CoinFree
  have h := cf_diffCore n r; have h' := cf_rdL (0 : Fin 42) 39 (n+1) [1,2,3,4]
  simp only [Prog.CoinFree] at *; simp [parseP,Prog.coinFreeB,h,h']

variable (q : Params) (k : ℕ)
noncomputable def postMP (Mh : Machine) (T : ℕ) : Machine :=
  (Carry.onFirst (dec1MP q) (n1B q T)).andThenLin
    ((rdM1 q T).andThenLin ((loopQ q k Mh T).andThenLin (fin2MP (fin2B q) (q.depth+1))))

/-- The post-processing of a hash implementation. -/
noncomputable def postQP (implh : Impl CRHash.sig) : Machine :=
  postMP q k (implh.machine CRHash.Alg.hash) (MerkleDamgard.setupTime implh)

theorem deterministic_postMP (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (postMP q k Mh T).Deterministic :=
  Carry.deterministic_andThenLin _ _ (Carry.deterministic_onFirst _ (det_dec1MP q) _)
    (Carry.deterministic_andThenLin _ _
      (XProg.deterministic_toMachineT _ coinFree_rd1 _ _ _)
      (Carry.deterministic_andThenLin _ _ (deterministic_loopM _ hMh _ _ _ _ _)
        (det_fin2MP _ _)))

theorem deterministic_postQP (implh : Impl CRHash.sig) : (postQP q k implh).Deterministic :=
  deterministic_postMP q k _ (implh.deterministic CRHash.Alg.hash rfl) _

/-! ### The output law -/

section Law

variable (Mh : Machine) (F : List Bool → List Bool) (l : List Bool) (T : ℕ)
  (hF : ∀ z, okL q.itemLen q.digestLen z = true →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, z])).support, w = MultiTapeTM.frame (F z))
  (hFl : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length = q.digestLen)
  (hl : l.length ≤ T)

include hF hFl hl in
/-- **The loop and the final table** on the data `p` with the flag `b`. -/
theorem run_coreP (p : ℕ × List Bool × List Bool × List (List Bool) × List (List Bool))
    (hp : GoodD q p) (b : Bool) :
    ((loopQ q k Mh T).andThenLin (fin2MP (fin2B q) (q.depth+1))).run
      (x0W l [b] l (Qof p) (opsOf q p)) =
      PMF.pure (if b then
        (match extract F p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 with
          | some (u, v) => encodeTuple [u, v]
          | none => [])
      else []) := by
  have hf : ∀ w : List Bool, (w.length = q.itemLen ∨ w.length = 2 * q.digestLen) →
      (F w).length = q.digestLen := fun w hw => hFl w (by simp [okL, hw])
  obtain ⟨Sf, ro, hex⟩ := exec_two q F hf p hp
  have hwa : q.itemLen ≤ wmQ q := by unfold wmQ; omega
  have hwt : 2 * q.digestLen ≤ wmQ q := by unfold wmQ; omega
  have hFl' : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length ≤ wmQ q := by
    intro z hz; rw [hFl z hz]; unfold wmQ; omega
  have hQ0 := bnd_Qof q p hp
  have hQl := length_Qof q p hp
  have hol := length_opsOf q p
  have hst : stB0 (wmQ q) (hPw q k) l [b] (Qof p) (opsOf q p) = stBQ q k + 6 * l.length := by
    simp only [stB0, stBQ, hQl, hol, List.length_singleton]
  have hx := length_tab1_le q
  have hxl : (x0W l [b] l (Qof p) (opsOf q p)).length ≤ xB q T := by
    have h1 := length_encodeTuple_le' (wmQ q) (nOps q) _ hQ0 (le_of_eq hQl)
    have h2 := length_opsW (opsOf q p)
    rw [hol] at h2
    rw [x0W_eq]
    simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
      List.length_nil, List.length_singleton, xB, tabB]
    omega
  have hlen : (p.2.1 :: climbInputs F p.1 0 (F p.2.1) p.2.2.2.1).length = q.depth+1 := by
    simp [length_climbInputs,hp.2.2.1]
  have hlen' : (p.2.2.1 :: climbInputs F p.1 0 (F p.2.2.1) p.2.2.2.2).length = q.depth+1 := by
    simp [length_climbInputs,hp.2.2.2.1]
  have hout := length_out_le F q.itemLen q.digestLen (wmQ q) [b] (Qof p) (opsOf q p) _ _ _ _ hex
    hwa hwt hFl' hQ0
  rw [hol, List.length_singleton] at hout
  rw [Machine.run_andThenLin, loopQ, ← hol,
    run_loopM_bnd Mh F q.itemLen q.digestLen (wmQ q) (hPw q k) l [b] l (Qof p) (opsOf q p)
      _ _ _ _ _ _ _ hex hF hwa hwt hFl' hQ0 hxl
      (by rw [hst, nRB]; omega) (by rw [hst, nQB]; omega),
    PMF.pure_bind]
  have hh := run_fin2MP (fin2B q) b (encodeTuple Sf) (encodeTuple ro) _ _ (hlen.trans hlen'.symm) hout
  rw [hlen] at hh; rw [hh]; cases b
  · rfl
  · simp only [ite_true]; unfold extract result
    cases lastDiff (p.2.1 :: climbInputs F p.1 0 (F p.2.1) p.2.2.2.1)
      (p.2.2.1 :: climbInputs F p.1 0 (F p.2.2.1) p.2.2.2.2) <;> rfl

include hF hFl hl in
/-- **The output law of the explicit post-processing.** -/
theorem run_postMP (out : List Bool) (hout : out.length ≤ outBound q) :
    (postMP q k Mh T).run (encodeTuple [out, l]) = PMF.pure (post q F out) := by
  have ht := length_tab1_le q out
  rw [postMP, Machine.run_andThenLin, Prog.encodeTuple_cons,
    Carry.run_onFirst _ _ _ _ (by
      simp only [List.length_append, Prog.length_frame, Prog.encodeTuple_single, n1B]; omega),
    run_dec1MP q _ hout, PMF.pure_map, PMF.pure_bind, Machine.run_andThenLin,
    Prog.encodeTuple_single, rdM1, run_toMachineT_pure wf_rd1 coinFree_rd1 _ _ (by
      simp only [List.length_append, Prog.length_frame, rdB1]; omega),
    run_rd1, PMF.pure_bind]
  have e : MultiTapeTM.frame l ++ MultiTapeTM.frame l ++ tab1 q out =
      x0W l [(pData q out).isSome] l (Qof (qd q out)) (opsOf q (qd q out)) := by
    rw [x0W_eq]; rfl
  rw [e, run_coreP q k Mh F l T hF hFl hl _ (qd_good q out), post_eq]
  congr 1
  unfold qd
  rcases pData q out with _ | ⟨j, x, x', ss, ss'⟩ <;> rfl

end Law

/-- **The explicit post-processing meets the bounded interface.** -/
theorem postSpecB_postQP (ht : 0 < q.digestLen) (implh : Impl CRHash.sig)
    (f : List Bool → List Bool → List Bool) (hc : CompressesBy q k implh f)
    (hwd : CRHash.WellDefined (hParams q k) implh) :
    PostSpecB q k implh f (postQP q k implh) := by
  intro Λ hΛ out hout
  exact run_postMP q k _ (f Λ) Λ _ (hF_of q k ht implh f hc hwd Λ hΛ)
    (fun z hz => length_f_of_wd q k implh f hc hwd Λ hΛ z (by simpa [okL] using hz))
    (MerkleDamgard.length_le_of_mem_setup _ implh Λ hΛ) out hout

end Foundations.MerkleTree.MTP
