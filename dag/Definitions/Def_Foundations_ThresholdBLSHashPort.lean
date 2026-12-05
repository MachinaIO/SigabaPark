import Definitions.Def_Foundations_SigChallengeIDPublicSign

/-! The threshold hash port forwards the original word on ordinary BLS channel one. -/
namespace Foundations.ThresholdBLSHashPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP MRoutine EtMR ElGamalM
open CSM.QueryPhase
open SigChallengeIDControlPorts (W)
open SigChallengeIDPublicSign (stage sent send clean receive budget clock)
open MultiTapeTM (frame)

noncomputable def engine (M : Machine) (T L : ℕ) :=
  (takePhase (Op:=Fin 2) T (eT M)).seq ((view 2 M (stage T L)).seq
    ((queryPhase (1:Fin 2) (eQ M)).seq (view 2 M clean)))
noncomputable def routine (M : Machine) (T L K : ℕ) := fwdF (engine M T L) (clock T L K)

theorem runs {U : Type} (O : Fin 2 × W → StateT U PMF W) (M : Machine) (T L K : ℕ) (q st : W)
    (hq : q.length≤T) (hs : st.length≤K) : Relay.FwdRuns O (routine M T L K) (Inline.layout q [] st)
      (fun u => (O (1,q) u).map fun r => (Inline.layout q (r.1.take L) st,r.2)) := by
  let B := budget T L K
  have a := at_take 2 M T q st
  rw [List.take_of_length_le (by omega : q.length≤T+1)] at a
  have hst : st.length≤B := by dsimp [B,budget];omega
  have p := cf_frmN (36:Fin 42) 39 T
  have em := NumberKit.coinFree_emitW (36:Fin 42) (unary L)
  have cf : (stage T L).CoinFree := by simp only [CoinFree] at *;simp only [stage,coinFreeB,p,em,Bool.and_self]
  have b := at_view 2 M (stage T L) ⟨lf_frmN ..,DHM.lf_emitW ..⟩ cf B q _
    (fits_upd (fits_lv (a:=[]) (w:=st) (B:=B) (by simp) hst) 39 (show q.length≤B by dsimp [B,budget];omega))
  rw [send T L q st hq] at b
  let f (x : W) := G M q (Function.update (sent q st L) 37 (x.take L))
  have c := at_query M (1:Fin 2) L T q q (sent q st L) rfl hq rfl rfl
  let g (z : Store (nT M)) : Call (ops:=2) := pure (G M q (lv (z (eW M 37)) st))
  have d (x : W) : At (view 2 M clean) (clean.timeBoundT (fun _ => B)) (f x) (g (f x)) := by
    have fit₁ := fits_upd (fits_lv (a:=[]) (w:=st) (B:=B) (by simp) hst) 36
      (show (frame q++unary L).length≤B by simp [unary,B,budget];omega)
    have fit₂ := fits_upd fit₁ 37 ((List.length_take_le L x).trans (show L≤B by dsimp [B,budget];omega))
    have law := at_view 2 M clean ⟨trivial,trivial,trivial⟩ rfl B q (Function.update (sent q st L) 37 (x.take L)) fit₂
    simpa only [receive,f,g,G_eW,Function.update_self] using law
  have act := thenPure a (thenPure b (thenReply 1 q f g c d))
  have sr : SRuns (engine M T L) (clock T L K) (fun v => v=G M q (lv [] st)) (fun _ => ProbOracleComp.query (1,q) >>= fun x => g (f x)) := by
    rintro _ rfl;exact act
  have law := fwdRuns_of_sruns O _ _ sr _ rfl
  simp only [routine,layout_G,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,ProbOracleComp.runWith_pure,
    g,f,G_eW,Function.update_self,PMF.bind_pure_comp] at law ⊢
  convert law using 1
  funext u;exact (PMF.bind_pure_comp ..).symm

end Foundations.ThresholdBLSHashPort
