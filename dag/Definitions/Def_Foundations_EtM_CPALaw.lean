import Definitions.Def_Foundations_EtM_CPAMain

/-!
# The law of `B_cpa`'s main handler routine

`law_main`: on the store `layout q [] (encS ko)`, the program of the main routine
(`sruns_main`) against any host oracle whose answers have at most `limE e` bits is the joint
oracle `oj0` (the emulated challenger `EtM.cpaEmu` with `S(k_m, ·)`), its answer and new state
written through `layout`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.EtMR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM

variable (secBits : ℕ) (pE : Cipher.Params) (pM : MAC.Params) (e : Impl Cipher.sig)
  (mac : Impl MAC.sig)

theorem law_main {τ : Type} (O' : Fin 1 × List Bool → StateT τ PMF (List Bool))
    (hO' : ∀ q u, ∀ r ∈ (O' q u).support, r.1.length ≤ limE e)
    (F : (Fin (nT (Sm mac)) → List Bool) →
      ProbOracleComp (fun _ : Fin 1 × List Bool => List Bool) (Fin (nT (Sm mac)) → List Bool))
    (hF : ∀ s, F s = (pure (Function.update s (eT (Sm mac) tOut)
      ((s (eT (Sm mac) tIn)).take (Lq pE.msgLens + 1))) >>=
      fun s => ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
        Prog.denote (stA (Nc pE pM e mac) (Lq pE.msgLens) (limE e) (lsE pE))
          (fun i => s (eW (Sm mac) i)))) >>= fun s' =>
      if s' (eW (Sm mac) 29) = [] then
        ProbOracleComp.sample ((embedF (eW (Sm mac)) s') <$>
          Prog.denote (Prog.nop (2 : Fin 42)) (fun i => s' (eW (Sm mac) i)))
      else ((((fun w => Function.update s' (eQ (Sm mac) tOut) (w.take (limE e))) <$>
        ProbOracleComp.query ((0 : Fin 1), Qf pE mac s')) >>= fun s =>
        ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
          Prog.denote (stB (MAC.paramsWord pM) (Nc pE pM e mac)) (fun i => s (eW (Sm mac) i)))) >>=
        fun s => ProbOracleComp.sample ((fun w => Function.update s (eB (Sm mac) (outW (Sm mac))) w) <$>
          (Sm mac).machine.run (ProbComp.uniform Bool) (fun o => o.elim0) (Sm mac).time
            (s (eB (Sm mac) (inW (Sm mac)))))) >>=
        fun s => ProbOracleComp.sample ((embedF (eW (Sm mac)) s) <$>
          Prog.denote (stC (Nc pE pM e mac)) (fun i => s (eW (Sm mac) i))))
    (q : List Bool) (ko : Option (List Bool)) (hk : InvK pM.keyLen ko) (u : τ) :
    ProbOracleComp.runWith O' (F (G (Sm mac) q (lv [] (encS ko)))) u =
      (oj0 secBits pE pM mac O' q ko u).map
        fun r => (G (Sm mac) q (lv r.1 (encS r.2.1)), r.2.2) := by
  rw [hF]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
  rw [take_V1, ProbOracleComp.runWith_sample, eval_viewCF _ (cf_stA _ _ _ _), run_V1, PMF.pure_map,
    PMF.pure_bind]
  dsimp only
  simp only [G_eW (Mc := Sm mac) q _ 29, V2_29]
  by_cases hg : (okQ pE q && decide (ko ≠ none)) = true
  · rw [if_neg (by rw [hg]; simp [EtMM.flagW])]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨hq, hko⟩ := hg
    obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.mp hko
    have hkl : k.length = pM.keyLen := hk k rfl
    have hQf : Qf pE mac (G (Sm mac) q (V2 pE e (some k) q)) = q := by
      simp only [Qf, G_zero]; exact take_eq_of_valid pE q hq
    rw [hQf]
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample, PMF.bind_map, PMF.map_bind]
    have h' : (CPACipher.lorPair (EtM.params secBits pE pM) false q).isSome = true := hq
    simp only [oj0, EtM.cpaEmu, h', if_true, PMF.map_bind, PMF.map_comp]
    rw [PMF.bind_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r hr => ?_
    have hR : r.1.take (limE e) = r.1 := List.take_of_length_le (hO' _ _ r hr)
    have hRl : r.1.length ≤ limE e := hO' _ _ r hr
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id, hR]
    rw [eQ_out, update_G, show Function.update (V2 pE e (some k) q) 37 r.1 = V3 pE e k q r.1 from rfl,
      eval_viewCF _ (cf_stB _ _), run_V3 pE pM e mac k q r.1 hkl hRl, PMF.pure_map, PMF.pure_bind]
    dsimp only
    have h40 : G (Sm mac) q (V4 pE pM e k q r.1) (eB (Sm mac) (inW (Sm mac))) =
        encodeTuple [MAC.paramsWord pM, k, r.1] := by
      rw [eB_inW, G_eW]; simp [V4]
    rw [h40, ProbComp.eval_map,
      show ProbComp.eval ((Sm mac).machine.run (ProbComp.uniform Bool) (fun o => o.elim0)
        (Sm mac).time (encodeTuple [MAC.paramsWord pM, k, r.1])) =
        (Sm mac).run (encodeTuple [MAC.paramsWord pM, k, r.1]) from rfl,
      PMF.map_comp, PMF.bind_map, sign_eq, PMF.map_comp, ← PMF.bind_pure_comp]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun w hw => ?_
    have hwl := length_le_time_of_mem (Sm mac) _ w hw
    simp only [Function.comp_apply]
    rw [eB_outW, update_G, show Function.update (V4 pE pM e k q r.1) 41 w = V5 pE pM e k q r.1 w
      from rfl, eval_viewCF _ (cf_stC _), V5_end pE pM e mac k q r.1 w hkl hRl hwl, PMF.pure_map]
    rfl
  · have hg0 : (okQ pE q && decide (ko ≠ none)) = false := by simpa using hg
    rw [if_pos (by rw [hg0]; rfl), ProbOracleComp.runWith_sample, eval_viewCF _ cf_nop2, run_nop,
      V2_false pE e ko q hg0, PMF.pure_map]
    rcases ko with _ | k
    · simp [oj0, PMF.pure_map, encS]
    · have hq : okQ pE q = false := by simpa using hg0
      have h' : (CPACipher.lorPair (EtM.params secBits pE pM) false q).isSome = false := hq
      simp [oj0, EtM.cpaEmu, h', encS]

end Foundations.EtMR
