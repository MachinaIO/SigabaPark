import Definitions.Def_Foundations_HashSign_SLaw

/-!
# Hash-and-sign (Theorem 13.1): `B_S` has the reduction law `SReductionLaw`

Boneh–Shoup (v0.6), proof of Theorem 13.1 (p. 533). **`sReductionLaw_machBS`**: for every
signature implementation `s`, hash implementation `hI` and adversary `A`, the explicit machine
`machBS … A` (`Def_Foundations_HashSign_SRed`) satisfies `HashSign.SReductionLaw` with the
post-processing `postS`. The proof unfolds the layers of the machine:

1. `InlineFwd.runWith_fwdMachine` with the routines' specification (`fwdRuns_HfS`, `ojS_inv`);
2. `InSubmit.runWith_submit_le`: the input query on channel `4` (`oj4_eq`: `Λ ←R P`, `pk` stored);
3. `OutQ.runWith_outQuery`: the output query on channel `3` (`oj3_eq`: `postS`);
4. `runWith_clk` and `cut_eq`: the clock changes nothing;
5. `Fetch.runWith_fetch` and `oj1_eq`: `A` gets `advInput Λ pk`;
6. `Relay.runWith_stateMap` and `oj0_eq`: `A`'s signing queries are answered by `sEmu`;
7. `CRHash.setup` is `dec1` of `P`'s output.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.HashSignS

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.SchnorrIDR NumberKit

section Main

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig) (A : Machine 1)

theorem oj3_le {τ : Type} (sp : SPar) (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (b : List Bool) (st : (List Bool × List Bool) × τ) :
    ∀ r ∈ (ojS sp O' (3, b) st).support, r.1.length ≤ sp.La := by
  intro r hr
  unfold ojS at hr
  have e1 : ((3 : Fin 5), b).1 = 3 := rfl
  simp only [e1, show ((3 : Fin 5) = 0) = False from by decide,
    show ((3 : Fin 5) = 1) = False from by decide, show ((3 : Fin 5) = 2) = False from by decide,
    ↓reduceIte, PMF.mem_support_map_iff] at hr
  obtain ⟨W, -, rfl⟩ := hr
  exact List.length_take_le _ _

/-- **The clock's cuts change nothing.** -/
theorem cut_eq {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool)) :
    cutO (spr secBits pS pH s hI A).L (spr secBits pS pH s hI A).La
        (fun q => ojS (spr secBits pS pH s hI A) O' (q.1.castSucc.castSucc, q.2)) =
      fun q => ojS (spr secBits pS pH s hI A) O' (q.1.castSucc.castSucc.castSucc, q.2) := by
  set sp := spr secBits pS pH s hI A with hsp
  have hNL : sp.N ≤ sp.La := by unfold SPar.La; omega
  funext q t
  obtain ⟨o, b⟩ := q
  unfold cutO ojS
  fin_cases o
  · have c0 : ((⟨0, by omega⟩ : Fin 2).castSucc.castSucc.castSucc : Fin 5) = 0 := rfl
    simp only [c0, ↓reduceIte, List.take_take, min_self]
    split_ifs
    · rw [PMF.map_bind]
      congr 1
      funext W
      rw [PMF.map_comp]
      congr 1
      funext r
      simp only [Function.comp_apply, List.take_take, min_eq_right hNL]
    · rw [PMF.pure_map]; simp
  · have c1 : ((⟨1, by omega⟩ : Fin 2).castSucc.castSucc.castSucc : Fin 5) = 1 := rfl
    simp only [c1, show ((1 : Fin 5) = 0) = False from by decide, ↓reduceIte, PMF.pure_map,
      List.take_take]
    unfold SPar.Lf SPar.La
    rw [min_self]

theorem hx_le (k : List Bool × List Bool) (hk : k ∈ (Signature.keyGen pS s).support) :
    (encodeTuple [Signature.paramsWord pS, k.1]).length ≤ Nx pS s := len_x pS s k hk

/-- **The reduction law of `B_S`.** -/
theorem sReductionLaw_machBS :
    HashSign.SReductionLaw secBits pS pH s hI A (machBS secBits pS pH s hI A) := by
  set sp := spr secBits pS pH s hI A with hsp
  have hg := spr_good secBits pS pH s hI A
  refine ⟨postS pH hI sp, postS_spec secBits pS pH s hI A, fun k hk => ?_⟩
  set O' := Signature.signOracle pS s none k.2 with hO'
  set x := encodeTuple [Signature.paramsWord pS, k.1] with hx
  set Oj := ojS sp O' with hOj
  set C := clk (Fetch.fetch A) sp.L sp.La with hC
  set Oq := OutQ.outQuery C sp.La with hOq
  have hxl : x.length ≤ Nx pS s := hx_le pS s k hk
  have hL3 : ∀ b s', ∀ r ∈ ((fun q => Oj (q.1.castSucc, q.2)) (Fin.last 3, b) s').support,
      r.1.length ≤ sp.La := fun b s' r hr => oj3_le sp O' b s' r hr
  -- 1. the inliner
  have h1 : (machBS secBits pS pH s hI A).runWith O' x [] =
      ((A5 secBits pS pH s hI A).runWith Oj x (([], []), [])).map fun r => (r.1, r.2.2) :=
    InlineFwd.runWith_fwdMachine (HfS sp) (A5 secBits pS pH s hI A) (encS ([], [])) (QS sp) sp.La
      O' encS (InvS sp.N) Oj (hQS sp) (fun o b st _ hs => fwdRuns_HfS sp hg O' o b st hs)
      (fun o b st t _ hs r hr => ojS_inv sp hg O' o b st t hs r hr) ([], []) ⟨by simp, by simp⟩
      rfl x []
  -- 2. the input
  have h2 : (A5 secBits pS pH s hI A).runWith Oj x (([], []), []) =
      (Oj (Fin.last 4, x) (([], []), [])).bind fun r =>
        Oq.runWith (fun q => Oj (q.1.castSucc, q.2)) x r.2 :=
    InSubmit.runWith_submit_le Oq (Nx pS s) Oj x hxl _ fun r _ =>
      OutQ.halts_outQuery C sp.La _ x r.2 (halts_clk _ _ _ _ x r.2) hL3
  -- 3. the output
  have h3 : ∀ st, Oq.runWith (fun q => Oj (q.1.castSucc, q.2)) x st =
      (C.runWith (fun q => Oj (q.1.castSucc.castSucc, q.2)) x st).bind fun r =>
        Oj (3, r.1) r.2 := fun st =>
    OutQ.runWith_outQuery C sp.La _ x st (halts_clk _ _ _ _ x st) hL3
  -- 4. the clock and 5. the fetch
  have h45 : ∀ st, C.runWith (fun q => Oj (q.1.castSucc.castSucc, q.2)) x st =
      (Oj (1, []) st).bind fun r =>
        A.runWith (fun q => Oj (q.1.castSucc.castSucc.castSucc.castSucc, q.2)) r.1 r.2 := by
    intro st
    rw [hC, runWith_clk, cut_eq, Fetch.runWith_fetch]
    rfl
  -- 6. the signing queries
  have h6 : ∀ Λ pk (t : List (List Bool × List Bool)) (w : List Bool),
      A.runWith (fun q => Oj (q.1.castSucc.castSucc.castSucc.castSucc, q.2)) w ((Λ, pk), t) =
        (A.runWith (HashSign.sEmu pH hI Λ O') w t).map fun r => (r.1, ((Λ, pk), r.2)) := by
    intro Λ pk t w
    unfold Machine.runWith
    refine Relay.runWith_stateMap (HashSign.sEmu pH hI Λ O')
      (fun q => Oj (q.1.castSucc.castSucc.castSucc.castSucc, q.2)) (fun t => ((Λ, pk), t))
      (fun q u => ?_) _ t
    obtain ⟨o, m⟩ := q
    obtain rfl : o = 0 := Subsingleton.elim _ _
    exact oj0_eq secBits pS pH s hI A k.2 m Λ pk u
  -- assembly
  rw [h1, h2]
  have e4 : Oj (Fin.last 4, x) (([], []), []) =
      ((hI.machine CRHash.Alg.setup).run (MultiTapeTM.frame (CRHash.paramsWord pH))).map
        fun W => ([], ((StreamCipher.dec1 W, k.1), [])) :=
    oj4_eq secBits pS pH s hI A O' k.1 ([], []) [] hxl
  rw [e4, PMF.bind_map, PMF.map_bind]
  have hset : CRHash.setup pH hI = ((hI.machine CRHash.Alg.setup).run
      (MultiTapeTM.frame (CRHash.paramsWord pH))).map StreamCipher.dec1 := by
    rw [CRHash.setup, Glue.out1_eq_map _ _ (by decide), Prog.encodeTuple_single]
  rw [hset, PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro W hW
  have hΛ : (StreamCipher.dec1 W).length ≤ Nr secBits pS pH s hI A :=
    (length_dec1_le W).trans ((length_le_time_of_mem _ _ W hW).trans (by unfold Nr; omega))
  have hpk : k.1.length ≤ Nr secBits pS pH s hI A :=
    (HashSignM.len_keys_le pS s hk).1.trans (by unfold Nr Gt; omega)
  simp only [Function.comp_apply]
  rw [h3, h45, show Oj (1, []) ((StreamCipher.dec1 W, k.1), []) =
      PMF.pure (HashSign.advInput secBits pH (StreamCipher.dec1 W) k.1,
        ((StreamCipher.dec1 W, k.1), [])) from
      oj1_eq secBits pS pH s hI A O' [] _ _ _ hΛ hpk, PMF.pure_bind, h6, PMF.bind_map,
    PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have hrl : r.1.length ≤ Lr pS pH s A + 1 :=
    (StreamCipher.length_output_le A _ _ _ r hr).trans (by unfold Lr; omega)
  simp only [Function.comp_apply]
  rw [show Oj (3, r.1) ((StreamCipher.dec1 W, k.1), r.2) =
      (postS pH hI sp (StreamCipher.dec1 W) r.1).map
        (fun v => (v, ((StreamCipher.dec1 W, k.1), r.2))) from
      oj3_eq secBits pS pH s hI A O' r.1 _ k.1 r.2 hΛ hrl, PMF.map_comp]
  rfl

end Main

end Foundations.HashSignS
