import Definitions.Def_Foundations_SigChallengeIDPublicSign

/-! The signing port forwards one message to both ordinary BLS channels and returns the
two bounded replies. The hash lookup leaves the signing ledger untouched. -/
namespace Foundations.ThresholdBLSDoublePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP MRoutine EtMR ElGamalM
open CSM.QueryPhase GGMHM
open SigChallengeIDPublicSign (stage sent send budget)
abbrev W := List Bool

def keep : Prog 42 := .prim (.copy 38 37) ⨾ .prim (.clear 37)
def finish (L : ℕ) : Prog 42 := frmL 1 L [38,37] ⨾ .prim (.clear 36)
def held (q st sig : W) (L : ℕ) := Function.update (sent q st L) 38 sig

theorem keep_run (q st s : W) (L : ℕ) : keep.run (Function.update (sent q st L) 37 s)=held q st s L := by
  funext i;fin_cases i <;> rfl

theorem finish_run (q st s h : W) (L : ℕ) (hs : s.length≤L) (hh : h.length≤L) :
    (finish L).run (Function.update (held q st s L) 37 h)=lv (encodeTuple [s,h]) st := by
  rw [finish,run_seq,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [held,hs,hh])]
  funext i;fin_cases i <;> rfl

noncomputable def engine (M : Machine) (T L : ℕ) :=
  (takePhase (Op:=Fin 2) T (eT M)).seq ((view 2 M (stage T L)).seq
    ((queryPhase (0:Fin 2) (eQ M)).seq ((view 2 M keep).seq
      ((queryPhase (1:Fin 2) (eQ M)).seq (view 2 M (finish L))))))

def clock (T L K : ℕ) := let B := budget T L K
  takeTime T+((stage T L).timeBoundT (fun _ => B)+(queryTime T L+
    (keep.timeBoundT (fun _ => B)+(queryTime T L+(finish L).timeBoundT (fun _ => B)))))

noncomputable def routine (M : Machine) (T L K : ℕ) := fwdF (engine M T L) (clock T L K)

theorem runs {U : Type} (O : Fin 2 × W → StateT U PMF W) (M : Machine) (T L K : ℕ) (q st : W)
    (hq : q.length≤T) (hs : st.length≤K) : Relay.FwdRuns O (routine M T L K) (Inline.layout q [] st)
      (fun u => (O (0,q) u).bind fun s => (O (1,q) s.2).map fun h =>
        (Inline.layout q (encodeTuple [s.1.take L,h.1.take L]) st,h.2)) := by
  let B := budget T L K
  have hL : L≤B := by dsimp [B,budget];omega
  have hq' : q.length≤B := by dsimp [B,budget];omega
  have base := fits_lv (a:=[]) (w:=st) (B:=B) (by simp) (by dsimp [B,budget];omega)
  have fit := fits_upd base 36 (show (MultiTapeTM.frame q++unary L).length≤B by simp [unary,B,budget];omega)
  have a := at_take 2 M T q st
  rw [List.take_of_length_le (by omega : q.length≤T+1)] at a
  have cf : (stage T L).CoinFree := by
    have p := cf_frmN (36:Fin 42) 39 T
    have em := NumberKit.coinFree_emitW (36:Fin 42) (unary L)
    simp only [CoinFree] at *
    simp only [stage,coinFreeB,p,em,Bool.and_self]
  have b := at_view 2 M (stage T L) ⟨lf_frmN ..,DHM.lf_emitW ..⟩ cf B q _ (fits_upd base 39 hq')
  rw [send T L q st hq] at b
  let first (s : W) := G M q (Function.update (sent q st L) 37 (s.take L))
  have c := at_query M (0:Fin 2) L T q q (sent q st L) rfl hq rfl rfl
  let tail (z : Store (nT M)) : Call (ops:=2) := do
    let h ← ProbOracleComp.query (1,q)
    pure (G M q (lv (encodeTuple [z (eW M 37),h.take L]) st))
  have rest (s : W) :
      At ((view 2 M keep).seq ((queryPhase (1:Fin 2) (eQ M)).seq (view 2 M (finish L))))
        (keep.timeBoundT (fun _ => B)+(queryTime T L+(finish L).timeBoundT (fun _ => B)))
        (first s) (tail (first s)) := by
    have sl := (List.length_take_le L s).trans hL
    have k := at_view 2 M keep ⟨trivial,trivial⟩ rfl B q _ (fits_upd fit 37 sl)
    change At _ _ (first s) (pure (G M q (keep.run (Function.update (sent q st L) 37 (s.take L))))) at k
    rw [keep_run] at k
    have ask := at_query M (1:Fin 2) L T q q (held q st (s.take L) L) rfl hq rfl rfl
    let mid (h : W) := G M q (Function.update (held q st (s.take L) L) 37 (h.take L))
    let done' (z : Store (nT M)) : Call (ops:=2) := pure (G M q (lv (encodeTuple [s.take L,z (eW M 37)]) st))
    have last (h : W) : At (view 2 M (finish L)) ((finish L).timeBoundT (fun _ => B)) (mid h) (done' (mid h)) := by
      have fc := SchnorrM.SchnorrImpl.cf_seq (cf_frmL (1:Fin 42) L [38,37]) (show (Prog.prim (.clear (36:Fin 42))).CoinFree from rfl)
      have f := at_view 2 M (finish L) ⟨lf_frmL ..,trivial⟩ fc B q _
        (fits_upd (fits_upd fit 38 sl) 37 ((List.length_take_le L h).trans hL))
      change At _ _ (mid h) (pure (G M q ((finish L).run (Function.update (held q st (s.take L) L) 37 (h.take L))))) at f
      rw [finish_run _ _ _ _ _ (List.length_take_le ..) (List.length_take_le ..)] at f
      simpa only [mid,done',G_eW,Function.update_self] using f
    simpa only [tail,first,done',mid,G_eW,Function.update_self] using thenPure k (thenReply 1 q mid done' ask last)
  have act := thenPure a (thenPure b (thenReply 0 q first tail c rest))
  have sr : SRuns (engine M T L) (clock T L K) (fun v => v=G M q (lv [] st))
      (fun _ => ProbOracleComp.query (0,q) >>= fun x => tail (first x)) := by
    rintro _ rfl;exact act
  have law := fwdRuns_of_sruns O _ _ sr _ rfl
  simp only [routine,layout_G,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure,first,tail,G_eW,Function.update_self,PMF.bind_pure_comp] at law ⊢
  convert law using 1
  funext u
  apply congrArg (PMF.bind _)
  funext s
  exact (PMF.bind_pure_comp ..).symm

end Foundations.ThresholdBLSDoublePort
