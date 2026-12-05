import Definitions.Def_Foundations_MerkleTree_PostLoop

/-!
# Explicit machines for the Merkle tree hash `H` and the prover `P`

Boneh–Shoup (v0.6), Section 8.9.1 (pp. 320–323): `H(Λ, T)` is the Merkle tree hash of the data
set `T = (x₁, …, x_{2^d})` (Fig. 8.12) and `P(Λ, i, xᵢ, T)` the Merkle proof of leaf `i` (8.16).
Both run the post-order tree program `opsT d` (`2^{d+1} − 1` hash calls,
`Def_Foundations_MerkleTree_Stack`) on one re-entered copy of the hash machine `Mh`:

  `hM Mh T = prepHM ; loopI Mh T 0 ; finHM`,  `pM Mh T = prepPM ; loopI Mh T 2^d ; finPM`.

1. `prepHM` / `prepPM` (compiled tape programs `progH`, `progP`): from the input
   `encodeTuple [pw_ADS, Λ, ⟨T⟩]` (resp. `encodeTuple [pw_ADS, Λ, 1^i, x, ⟨T⟩]`) write the input
   `x0W Λ aux Λ T (opsT d)` of the loop machine, with `aux = []` (resp. `aux = 1^i`);
2. `loopI` (`loopM` of `Def_Foundations_MerkleTree_LoopMachine`, `2^{d+1}` rounds): by
   `exec_opsT` and `run_loopM_bnd` it outputs `encodeTuple [aux, ⟨[root]⟩, ⟨inT⟩, ⟨PO⟩]`, with `PO`
   the digests of the tree in post-order (`run_loopI`);
3. `finHM` / `finPM`: fixed tables on the output of the loop (at most `outB …` bits, independent
   of `Λ`): `finH` returns the stack `encodeTuple [root]`; `finP` returns
   `encodeTuple [encodeTuple (pathPO d (|aux| − 1) PO)]`, the Merkle proof (`pathPO_PO`).

**`run_hM`**: on a data set (`2^d` items of `a` bits) and `|Λ| ≤ T`, `hM` outputs
`encodeTuple [root (F) d T]`; **`run_pM`**: for `1 ≤ i ≤ 2^d` and `|x| ≤ a`, `pM` outputs
`encodeTuple [encodeTuple (path F d T (i − 1))]`; both when `Mh` computes `F` with `t`-bit outputs
on the accepted inputs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Foundations.MerkleTree.MTI

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.MerkleTree.MTS
  Foundations.MerkleTree.MTL Foundations.MerkleTree.MTQ Foundations.Glue

/-! ### The preparation programs -/

theorem a9_10 {x w g l p a t o h y c b : List Bool} :
    Prog.run (XProg.flat (appR 9 10 (by decide))) (cs2 x w g l p a t o h y c b) =
      cs2 x w g l p a t (o ++ h) h y c b := by
  simp only [appR, XProg.flat, Function.Embedding.coeFn_mk]
  rw [MLoop.run_map_appP (by decide)]; funext i; fin_cases i <;> rfl

/-- The common tail: write `frame Λ ++ frame Λ ++ frame ⟨T⟩ ++ W ++ frame aux`. -/
def pTail (W : List Bool) : XProg 17 :=
  .seq (appFr 9 3 (by decide)) <| .seq (appFr 9 3 (by decide)) <| .seq (appFr 9 4 (by decide)) <|
  .seq (.prog (Prog.putW 10 W)) <| .seq (appR 9 10 (by decide)) (appFr 9 15 (by decide))

theorem run_pTail (W x w g l p a t h y c b : List Bool) :
    Prog.run (XProg.flat (pTail W)) (cs2 x w g l p a t [] h y c b) 9 =
      MultiTapeTM.frame l ++ MultiTapeTM.frame l ++ MultiTapeTM.frame p ++ W ++
        MultiTapeTM.frame c := by
  simp only [pTail, XProg.flat, Prog.run_seq]
  rw [cs_appFr 9 3 _ (by decide) (by decide), upd9, cs_appFr 9 3 _ (by decide) (by decide), upd9,
    cs_appFr 9 4 _ (by decide) (by decide), upd9, cs_putW10, a9_10,
    cs_appFr 9 15 _ (by decide) (by decide), upd9]
  simp [cs2]

/-- The preparation of `H`. -/
def progH (W : List Bool) : XProg 17 :=
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 3 (by decide)) <|
  .seq (unfrX 0 4 (by decide)) (pTail W)

/-- The preparation of `P`. -/
def progP (W : List Bool) : XProg 17 :=
  .seq (unfrX 0 1 (by decide)) <| .seq (unfrX 0 3 (by decide)) <|
  .seq (unfrX 0 15 (by decide)) <| .seq (unfrX 0 1 (by decide)) <|
  .seq (unfrX 0 4 (by decide)) (pTail W)

theorem run_progH (W pw l Tw : List Bool) :
    Prog.run (XProg.flat (progH W)) (inputStore 0 (encodeTuple [pw, l, Tw])) 9 =
      MultiTapeTM.frame l ++ MultiTapeTM.frame l ++ MultiTapeTM.frame Tw ++ W ++
        MultiTapeTM.frame [] := by
  simp only [progH, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [inputStore_eq, cs_unfr01, cs_unfr03, cs_unfr04]
  simp only [List.nil_append]
  rw [run_pTail]

theorem run_progP (W pw l iw x Tw : List Bool) :
    Prog.run (XProg.flat (progP W)) (inputStore 0 (encodeTuple [pw, l, iw, x, Tw])) 9 =
      MultiTapeTM.frame l ++ MultiTapeTM.frame l ++ MultiTapeTM.frame Tw ++ W ++
        MultiTapeTM.frame iw := by
  simp only [progP, XProg.flat, Prog.run_seq, Prog.encodeTuple_cons, Prog.encodeTuple_nil]
  rw [inputStore_eq, cs_unfr01, cs_unfr03, u0_15, cs_unfr01, cs_unfr04]
  simp only [List.nil_append]
  rw [run_pTail]

theorem wf_progH (W : List Bool) : (progH W).WF := by
  simp [XProg.WF, progH, pTail, appR, unfrX, appFr, Prog.WF, Prog.wf_unfrP, Prog.wf_frP,
    MLoop.wf_appP, Prog.wf_putW]

theorem wf_progP (W : List Bool) : (progP W).WF := by
  simp [XProg.WF, progP, pTail, appR, unfrX, appFr, Prog.WF, Prog.wf_unfrP, Prog.wf_frP,
    MLoop.wf_appP, Prog.wf_putW]

theorem coinFree_progH (W : List Bool) : (progH W).CoinFree := by
  have h5 := Prog.coinFree_putW (10 : Fin 17) W
  have h8 := Prog.coinFree_unfrP
  have h9 := Prog.coinFree_frP
  have h10 := MLoop.coinFree_appP
  simp only [Prog.CoinFree] at h5 h8 h9 h10
  simp [XProg.CoinFree, progH, pTail, unfrX, appFr, appR, XProg.coinFreeB, Prog.coinFreeB, h5, h8,
    h9, h10]

theorem coinFree_progP (W : List Bool) : (progP W).CoinFree := by
  have h5 := Prog.coinFree_putW (10 : Fin 17) W
  have h8 := Prog.coinFree_unfrP
  have h9 := Prog.coinFree_frP
  have h10 := MLoop.coinFree_appP
  simp only [Prog.CoinFree] at h5 h8 h9 h10
  simp [XProg.CoinFree, progP, pTail, unfrX, appFr, appR, XProg.coinFreeB, Prog.coinFreeB, h5, h8,
    h9, h10]

theorem p2_pTail (W : List Bool) : ∃ A B, P2 (pTail W) A B := by
  obtain ⟨A, B, hA⟩ := p2_appFr
  obtain ⟨_, _, f2⟩ := p2_lf (Prog.putW 10 W) (Prog.loopFree_putW _ _)
  exact ⟨_, _, (hA 9 3 (by decide)).seq ((hA 9 3 (by decide)).seq ((hA 9 4 (by decide)).seq
    (f2.seq ((p2_appR 9 10 (by decide)).seq (hA 9 15 (by decide))))))⟩

theorem p2_progH (W : List Bool) : ∃ A B, P2 (progH W) A B := by
  obtain ⟨A, B, hT⟩ := p2_pTail W
  have hU := p2_unfrX
  exact ⟨_, _, (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq ((hU 0 4 (by decide)).seq hT))⟩

theorem p2_progP (W : List Bool) : ∃ A B, P2 (progP W) A B := by
  obtain ⟨A, B, hT⟩ := p2_pTail W
  have hU := p2_unfrX
  exact ⟨_, _, (hU 0 1 (by decide)).seq ((hU 0 3 (by decide)).seq ((hU 0 15 (by decide)).seq
    ((hU 0 1 (by decide)).seq ((hU 0 4 (by decide)).seq hT))))⟩

/-! ### The machines -/

variable (q : Params) (k secBits : ℕ)

/-- The constant part `encodeTuple [[], opsW (opsT d)]` of the input of the loop. -/
def Wd : List Bool := encodeTuple [[], opsW (opsT q.depth)]

theorem x0W_eq' (l aux : List Bool) (T : List (List Bool)) :
    MultiTapeTM.frame l ++ MultiTapeTM.frame l ++ MultiTapeTM.frame (encodeTuple T) ++ Wd q ++
      MultiTapeTM.frame aux = x0W l aux l T (opsT q.depth) := by
  rw [x0W_eq]
  simp [Wd, Prog.encodeTuple_cons, Prog.encodeTuple_nil]

/-- The number of hash calls of the tree program. -/
def nT : ℕ := (opsT q.depth).length

/-- The bound on the encoded data sets. -/
def TB : ℕ := 2 ^ q.depth * (2 * wmQ q + 1)

/-- The bound on the state words of the loop, without the `6 |Λ|` term (`X` bounds `|aux|`). -/
def stBI (X : ℕ) : ℕ :=
  stB (hPw q k).length X (wmQ q) (2 ^ q.depth) (nT q) (nT q + 1) (nT q) (nT q)

/-- The bound on the input of the loop. -/
def xBI (X T : ℕ) : ℕ := 4 * T + 2 + (2 * TB q + 1) + 1 + (2 * (2 * nT q) + 1) + (2 * X + 1)

/-- **The loop machine of the tree program.** -/
noncomputable def loopI (Mh : Machine) (T X : ℕ) : Machine :=
  loopM Mh (hPw q k) (2 * Mh.time + 1 + (stBI q k X + 6 * T) + xBI q X T) (stBI q k X + 6 * T)
    (xBI q X T) (nT q + 1)

/-- The final table of `H`: the stack. -/
noncomputable def finH (w : List Bool) : List Bool :=
  match decodeArgs 4 w with
  | some [_, s, _, _] => s
  | _ => []

/-- The final table of `P`: the Merkle proof of leaf `|aux|` from the post-order digests. -/
noncomputable def finP (w : List Bool) : List Bool :=
  match decodeArgs 4 w with
  | some [aux, _, _, row] =>
    match decodeArgs (nT q) row with
    | some ro => encodeTuple [encodeTuple (pathPO q.depth (aux.length - 1) ro)]
    | none => []
  | _ => []

/-- The final machine of `H`. -/
noncomputable def finHM : Machine := fixM (outB 0 (wmQ q) (nT q)) finH []

/-- The final machine of `P`. -/
noncomputable def finPM : Machine := fixM (outB (2 ^ q.depth) (wmQ q) (nT q)) (finP q) []

/-- The bound on the inputs of `H`. -/
def nPH (T : ℕ) : ℕ := 2 * (adsPw q secBits).length + 2 * T + 2 * TB q + 3

/-- The bound on the inputs of `P`. -/
def nPP (T : ℕ) : ℕ :=
  2 * (adsPw q secBits).length + 2 * T + 2 * 2 ^ q.depth + 2 * q.itemLen + 2 * TB q + 5

/-- The preparation of `H` as a machine. -/
noncomputable def prepHM (T : ℕ) : Machine := XProg.toMachineT (progH (Wd q)) 0 9 (nPH q secBits T)

/-- The preparation of `P` as a machine. -/
noncomputable def prepPM (T : ℕ) : Machine := XProg.toMachineT (progP (Wd q)) 0 9 (nPP q secBits T)

/-- **The machine of `H`.** -/
noncomputable def hM (Mh : Machine) (T : ℕ) : Machine :=
  (prepHM q secBits T).andThenLin ((loopI q k Mh T 0).andThenLin (finHM q))

/-- **The machine of `P`.** -/
noncomputable def pM (Mh : Machine) (T : ℕ) : Machine :=
  (prepPM q secBits T).andThenLin ((loopI q k Mh T (2 ^ q.depth)).andThenLin (finPM q))

theorem deterministic_hM (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (hM q k secBits Mh T).Deterministic :=
  Carry.deterministic_andThenLin _ _ (XProg.deterministic_toMachineT _ (coinFree_progH _) _ _ _)
    (Carry.deterministic_andThenLin _ _ (deterministic_loopM _ hMh _ _ _ _ _)
      (deterministic_fixM _ _ _))

theorem deterministic_pM (Mh : Machine) (hMh : Mh.Deterministic) (T : ℕ) :
    (pM q k secBits Mh T).Deterministic :=
  Carry.deterministic_andThenLin _ _ (XProg.deterministic_toMachineT _ (coinFree_progP _) _ _ _)
    (Carry.deterministic_andThenLin _ _ (deterministic_loopM _ hMh _ _ _ _ _)
      (deterministic_fixM _ _ _))

/-! ### The laws -/

section Law

variable (Mh : Machine) (F : List Bool → List Bool) (l : List Bool) (Tt : ℕ)
  (hF : ∀ z, okL q.itemLen q.digestLen z = true →
    ∀ w ∈ (Mh.run (encodeTuple [hPw q k, l, z])).support, w = MultiTapeTM.frame (F z))
  (hFl : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length = q.digestLen)
  (hl : l.length ≤ Tt)
  (T : List (List Bool)) (hT : T.length = 2 ^ q.depth) (hTx : ∀ x ∈ T, x.length = q.itemLen)

theorem length_encT_le (hT : T.length = 2 ^ q.depth) (hTx : ∀ x ∈ T, x.length = q.itemLen) :
    (encodeTuple T).length ≤ TB q :=
  length_encodeTuple_le' (wmQ q) _ T (fun x hx => by rw [hTx x hx]; unfold wmQ; omega) hT.le

include hF hFl hl hT hTx in
/-- **The loop on the tree program.** -/
theorem run_loopI (X : ℕ) (aux : List Bool) (haux : aux.length ≤ X) :
    (loopI q k Mh Tt X).run (x0W l aux l T (opsT q.depth)) =
      PMF.pure (encodeTuple [aux, encodeTuple [root F q.depth T], encodeTuple (inT F q.depth T),
        encodeTuple (PO F q.depth T)]) ∧
    (encodeTuple [aux, encodeTuple [root F q.depth T], encodeTuple (inT F q.depth T),
        encodeTuple (PO F q.depth T)]).length ≤ outB X (wmQ q) (nT q) := by
  have hf : ∀ w : List Bool, (w.length = q.itemLen ∨ w.length = 2 * q.digestLen) →
      (F w).length = q.digestLen := fun w hw => hFl w (by simp [okL, hw])
  have hex : exec F (okL q.itemLen q.digestLen) (opsT q.depth) T [] [] [] =
      some ([], [root F q.depth T], inT F q.depth T, PO F q.depth T) := by
    have := exec_opsT F q.itemLen q.digestLen hf q.depth T [] [] [] [] [] hT hTx
    rw [List.append_nil, List.append_nil] at this
    rw [this]; rfl
  have hwa : q.itemLen ≤ wmQ q := by unfold wmQ; omega
  have hwt : 2 * q.digestLen ≤ wmQ q := by unfold wmQ; omega
  have hFl' : ∀ z, okL q.itemLen q.digestLen z = true → (F z).length ≤ wmQ q := by
    intro z hz; rw [hFl z hz]; unfold wmQ; omega
  have hQ0 : ∀ v ∈ T, v.length ≤ wmQ q := fun v hv => by rw [hTx v hv]; exact hwa
  have hst : stB0 (wmQ q) (hPw q k) l aux T (opsT q.depth) ≤ stBI q k X + 6 * Tt := by
    unfold stB0 stBI stB
    rw [hT]
    simp only [nT]
    omega
  have hxl : (x0W l aux l T (opsT q.depth)).length ≤ xBI q X Tt := by
    have h1 := length_encT_le q T hT hTx
    have h2 := length_opsW (opsT q.depth)
    rw [x0W_eq]
    simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append, Prog.length_frame,
      List.length_nil, xBI, nT]
    omega
  refine ⟨?_, ?_⟩
  · rw [loopI, nT, run_loopM_bnd Mh F q.itemLen q.digestLen (wmQ q) (hPw q k) l aux l T
      (opsT q.depth) _ _ _ _ _ _ _ hex hF hwa hwt hFl' hQ0 hxl (by omega) (by omega)]
  · have h := length_out_le F q.itemLen q.digestLen (wmQ q) aux T (opsT q.depth) _ _ _ _ hex hwa
      hwt hFl' hQ0
    refine h.trans ?_
    unfold outB nT
    omega

include hF hFl hl hT hTx in
/-- **The law of `H`**: the Merkle tree hash. -/
theorem run_hM :
    (hM q k secBits Mh Tt).run (encodeTuple [adsPw q secBits, l, encodeTuple T]) =
      PMF.pure (encodeTuple [root F q.depth T]) := by
  have h1 := length_encT_le q T hT hTx
  obtain ⟨hr, ho⟩ := run_loopI q k Mh F l Tt hF hFl hl T hT hTx 0 [] le_rfl
  rw [hM, Machine.run_andThenLin, prepHM, run_toMachineT_pure (wf_progH _) (coinFree_progH _) _ _
    (by simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append,
      Prog.length_frame, List.length_nil, nPH]; omega), run_progH, x0W_eq', PMF.pure_bind,
    Machine.run_andThenLin, hr, PMF.pure_bind, finHM, run_fixM_of_le _ _ ho]
  congr 1
  have h4 := decodeArgs_encodeTuple [[], encodeTuple [root F q.depth T], encodeTuple (inT F q.depth T),
    encodeTuple (PO F q.depth T)]
  simp only [List.length_cons, List.length_nil] at h4
  unfold finH
  rw [h4]

include hF hFl hl hT hTx in
/-- **The law of `P`**: the Merkle proof of leaf `i`. -/
theorem run_pM (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 ^ q.depth) (x : List Bool)
    (hx : x.length ≤ q.itemLen) :
    (pM q k secBits Mh Tt).run (encodeTuple [adsPw q secBits, l, unary i, x, encodeTuple T]) =
      PMF.pure (encodeTuple [encodeTuple (path F q.depth T (i - 1))]) := by
  have h1 := length_encT_le q T hT hTx
  have hu : (unary i).length = i := by simp [unary]
  obtain ⟨hr, ho⟩ := run_loopI q k Mh F l Tt hF hFl hl T hT hTx (2 ^ q.depth) (unary i)
    (by rw [hu]; exact hi2)
  rw [pM, Machine.run_andThenLin, prepPM, run_toMachineT_pure (wf_progP _) (coinFree_progP _) _ _
    (by simp only [Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.length_append,
      Prog.length_frame, List.length_nil, nPP, hu]; omega), run_progP, x0W_eq', PMF.pure_bind,
    Machine.run_andThenLin, hr, PMF.pure_bind, finPM, run_fixM_of_le _ _ ho]
  congr 1
  have h4 := decodeArgs_encodeTuple [unary i, encodeTuple [root F q.depth T],
    encodeTuple (inT F q.depth T), encodeTuple (PO F q.depth T)]
  simp only [List.length_cons, List.length_nil] at h4
  have h2 := decodeArgs_encodeTuple (PO F q.depth T)
  rw [length_PO, ← length_opsT] at h2
  unfold finP
  rw [h4]
  simp only
  rw [show nT q = (opsT q.depth).length from rfl, h2, hu]
  dsimp only
  rw [pathPO_PO]

end Law

end Foundations.MerkleTree.MTI
