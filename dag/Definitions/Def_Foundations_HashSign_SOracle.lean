import Definitions.Def_Foundations_HashSign_SProgs2

/-!
# Hash-and-sign (Theorem 13.1): the handler routines of `B_S` and their joint oracle

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). The signature adversary `B_S` inlines (with
`InlineFwd.fwdMachine`) a machine with five channels (`Def_Foundations_HashSign_SRed`): `0` the
signing queries of `A`, `1` the fetch of `A`'s input, `2` unused, `3` the output `(m, σ)` of `A`
(`OutQ.outQuery`), `4` the input `(params, pk)` of `B_S` (`InSubmit.submit`). Its handler state is
`(Λ, pk)`, encoded as `encodeTuple [Λ, pk]` (`encS`), and its host channel is `B_S`'s signing
challenger.

## The joint oracle (`ojS`)

For the parameters `sp` (`SPar`: the parameter word `pwH` of `H`, the word `pwP` of `S'`, the
message lengths `Ls`, the query prefix `L`, the bound `N`, the machines `H` and `P`), on
`((Λ, pk), t)`:

* `0` (query `b`, `C = take (L + 1) b`): if `|C| ∈ Ls`, `W ← H(encodeTuple [pwH, Λ, C])` and the host
  query `dec1 W` (the digest), its answer cut to `N` bits; otherwise `[]`;
* `1`: `take (10 N + 10) (frame pwP ++ frame (encodeTuple [Λ, pk]))` (that is `advInput Λ pk`);
* `2`: `[]`;
* `3`: `W ← H(encodeTuple [pwH, Λ, mF b])`, the answer `frame (dec1 W) ++ rF b` (the parse of
  `Def_Foundations_HashSign_SProgs2`), cut to `10 N + 10` bits;
* `4`: `W ← P(frame pwH)`, the state becomes `(dec1 W, pkF b)`, the answer `[]`.

## The routines (`HfS sp`)

Instances of the generic routine `gR` (`Def_Foundations_HashSign_SRoutine`) on the layout of the
padding machine `McS sp = padM (H.tapes + P.tapes)`, with the programs of
`Def_Foundations_HashSign_SProgs`/`SProgs2`.

**`fwdRuns_HfS`**: for good parameters (`SPar.Good`), every routine realizes `ojS` on the states
`InvS` (`|Λ|, |pk| ≤ N`); **`ojS_inv`**: `ojS` keeps `InvS` and answers with at most
`10 N + 10` bits.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

/-- The parameters of the routines. -/
structure SPar where
  pwH : List Bool
  pwP : List Bool
  Ls : List ℕ
  L : ℕ
  N : ℕ
  H : Machine
  P : Machine

namespace SPar

variable (sp : SPar)

/-- Good parameters. -/
structure Good : Prop where
  hL : sp.L + 2 ≤ sp.N
  hH : sp.H.time ≤ sp.N
  hP : sp.P.time ≤ sp.N
  hwH : sp.pwH.length ≤ sp.N
  hwP : sp.pwP.length ≤ sp.N

/-- The padding machine of the layout. -/
def Mc : Machine := padM (sp.H.tapes + sp.P.tapes)

theorem hHt : sp.H.tapes ≤ sp.Mc.tapes := by simp [Mc, padM]
theorem hPt : sp.P.tapes ≤ sp.Mc.tapes := by simp [Mc, padM]

/-- The bound of the fetch answer. -/
def Lf : ℕ := 10 * sp.N + 10

/-- The view bound. -/
def B : ℕ := 20 * sp.N + 20

/-- The bound of the answers of the joint oracle. -/
def La : ℕ := 10 * sp.N + 10

end SPar

/-- The encoded handler state. -/
def encS (s : List Bool × List Bool) : List Bool := encodeTuple [s.1, s.2]

/-- The handler states: both components of at most `N` bits. -/
def InvS (N : ℕ) (s : List Bool × List Bool) : Prop := s.1.length ≤ N ∧ s.2.length ≤ N

/-- **The joint oracle** of `B_S`. -/
noncomputable def ojS (sp : SPar) {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    Fin 5 × List Bool → StateT ((List Bool × List Bool) × τ) PMF (List Bool) := fun q st =>
  if q.1 = 0 then
    (if (q.2.take (sp.L + 1)).length ∈ sp.Ls then
      (sp.H.run (encodeTuple [sp.pwH, st.1.1, q.2.take (sp.L + 1)])).bind fun W =>
        (O' (0, StreamCipher.dec1 W) st.2).map fun r => (r.1.take sp.N, (st.1, r.2))
    else PMF.pure ([], st))
  else if q.1 = 1 then
    PMF.pure ((MultiTapeTM.frame sp.pwP ++ MultiTapeTM.frame (encS st.1)).take sp.Lf, st)
  else if q.1 = 2 then PMF.pure ([], st)
  else if q.1 = 3 then
    (sp.H.run (encodeTuple [sp.pwH, st.1.1, mF sp.pwH sp.L sp.N q.2 (encS st.1)])).map fun W =>
      ((MultiTapeTM.frame (StreamCipher.dec1 W) ++ rF sp.pwH sp.L sp.N q.2 (encS st.1)).take sp.La,
        st)
  else
    (sp.P.run (MultiTapeTM.frame sp.pwH)).map fun W =>
      ([], ((StreamCipher.dec1 W, pkF sp.L sp.N q.2 (encS st.1)), st.2))

/-- **The five routines.** -/
noncomputable def HfS (sp : SPar) : Fin 5 → Relay.FwdRoutine (nT sp.Mc) 1 := fun o =>
  if o = 0 then gR sp.Mc sp.H sp.hHt sp.L sp.N (P1s sp.pwH sp.Ls sp.N) (P2s sp.N sp.N) P3s sp.B sp.N
  else if o = 1 then gR sp.Mc sp.H sp.hHt sp.L sp.N (P1f sp.pwP (4 * sp.N + 2)) P12 P12 sp.B sp.N
  else if o = 2 then gR sp.Mc sp.H sp.hHt sp.L sp.N P0 P0 P0 sp.B sp.N
  else if o = 3 then gR sp.Mc sp.H sp.hHt sp.L sp.N (P1o sp.pwH sp.N) (P2o sp.N) P12 sp.B sp.N
  else gR sp.Mc sp.P sp.hPt sp.L sp.N (P1i sp.pwH sp.N) (P2i sp.N) P12 sp.B sp.N

/-! ### Shapes of the programs -/

theorem lf_P1s (pwH : List Bool) (Ls : List ℕ) (N : ℕ) : (P1s pwH Ls N).LoopFree :=
  ⟨trivial, lf_msgChk _, lf_emitW' _ _, trivial, lf_rdN _ _ _ _, lf_frmN _ _ _, trivial,
    lf_frmN _ _ _, lf_keepP _⟩
theorem cf_P1s (pwH : List Bool) (Ls : List ℕ) (N : ℕ) : (P1s pwH Ls N).CoinFree :=
  cf_seq2 (cf_prim' _) (cf_seq2 (cf_msgChk _) (cf_seq2 (cf_emitW42 _ _) (cf_seq2 (cf_prim' _)
    (cf_seq2 (cf_rdN _ _ _ _) (cf_seq2 (cf_frmN _ _ _) (cf_seq2 (cf_prim' _)
      (cf_seq2 (cf_frmN _ _ _) (cf_keepP _))))))))
theorem lf_P2s (N lim : ℕ) : (P2s N lim).LoopFree :=
  ⟨⟨⟨lf_frmN _ _ _, lf_setupZ _, lf_frmN _ _ _, lf_emitW' _ _, trivial⟩, lf_nop' _⟩, lf_keepP _⟩
theorem cf_P2s (N lim : ℕ) : (P2s N lim).CoinFree :=
  cf_seq2 (cf_ifBit' (cf_seq2 (cf_frmN _ _ _) (cf_seq2 (cf_setupZ _) (cf_seq2 (cf_frmN _ _ _)
    (cf_seq2 (cf_emitW42 _ _) (cf_prim' _))))) (cf_nop' _)) (cf_keepP _)
theorem lf_P3s : P3s.LoopFree := ⟨trivial, lf_keepP _⟩
theorem cf_P3s : P3s.CoinFree := cf_seq2 (cf_prim' _) (cf_keepP _)
theorem lf_P1f (pw : List Bool) (N : ℕ) : (P1f pw N).LoopFree :=
  ⟨lf_emitW' _ _, trivial, lf_frmN _ _ _, lf_keepP _⟩
theorem cf_P1f (pw : List Bool) (N : ℕ) : (P1f pw N).CoinFree :=
  cf_seq2 (cf_emitW42 _ _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_frmN _ _ _) (cf_keepP _)))
theorem lf_P12 : P12.LoopFree := lf_keepP _
theorem cf_P12 : P12.CoinFree := cf_keepP _
theorem lf_P0 : P0.LoopFree := lf_keepP _
theorem cf_P0 : P0.CoinFree := cf_keepP _
theorem lf_P1o (pwH : List Bool) (N : ℕ) : (P1o pwH N).LoopFree :=
  ⟨⟨lf_emitW' _ _, trivial, lf_rdN _ _ _ _, lf_frmN _ _ _⟩, ⟨trivial, lf_rdN _ _ _ _⟩,
    lf_frmN _ _ _, lf_keepP _⟩
theorem cf_P1o (pwH : List Bool) (N : ℕ) : (P1o pwH N).CoinFree :=
  cf_seq2 (cf_seq2 (cf_emitW42 _ _) (cf_seq2 (cf_prim' _) (cf_seq2 (cf_rdN _ _ _ _)
    (cf_frmN _ _ _)))) (cf_seq2 (cf_seq2 (cf_prim' _) (cf_rdN _ _ _ _))
      (cf_seq2 (cf_frmN _ _ _) (cf_keepP _)))
theorem lf_P2o (N : ℕ) : (P2o N).LoopFree :=
  ⟨lf_frmN _ _ _, lf_setupZ _, lf_frmN _ _ _, lf_moveN _ _ _, lf_keepP _⟩
theorem cf_P2o (N : ℕ) : (P2o N).CoinFree :=
  cf_seq2 (cf_frmN _ _ _) (cf_seq2 (cf_setupZ _) (cf_seq2 (cf_frmN _ _ _)
    (cf_seq2 (cf_moveN42 _ _ _) (cf_keepP _))))
theorem lf_P1i (pwH : List Bool) (N : ℕ) : (P1i pwH N).LoopFree :=
  ⟨⟨trivial, lf_rdN _ _ _ _, lf_rdN _ _ _ _⟩, lf_keepP _, lf_emitW' _ _⟩
theorem cf_P1i (pwH : List Bool) (N : ℕ) : (P1i pwH N).CoinFree :=
  cf_seq2 (cf_seq2 (cf_prim' _) (cf_seq2 (cf_rdN _ _ _ _) (cf_rdN _ _ _ _)))
    (cf_seq2 (cf_keepP _) (cf_emitW42 _ _))
theorem lf_P2i (N : ℕ) : (P2i N).LoopFree :=
  ⟨lf_frmN _ _ _, lf_setupZ _, lf_frmN _ _ _, lf_frmN _ _ _, lf_keepP _⟩
theorem cf_P2i (N : ℕ) : (P2i N).CoinFree :=
  cf_seq2 (cf_frmN _ _ _) (cf_seq2 (cf_setupZ _) (cf_seq2 (cf_frmN _ _ _)
    (cf_seq2 (cf_frmN _ _ _) (cf_keepP _))))

end Foundations.HashSignS
