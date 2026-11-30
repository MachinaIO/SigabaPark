import Definitions.Def_Foundations_PKEHeaderSetup
import Definitions.Def_Foundations_PKE_HybridPhase

/-! The public-view channel parses the saved public key and frames the target
parameters together with it while preserving the entire private log. -/
namespace Foundations.PKE.HeaderDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib AuthenticatedHeader HeaderRelay HeaderReplay
open ElGamalM EtMR MRoutine

def fetchP (pw : Word) (B : ℕ) : Prog 42 :=
  .prim (.copy 14 2) ⨾ rdN 18 14 16 (B+1) ⨾ rdN 15 14 16 (B+1) ⨾ rdN 17 14 16 (B+1) ⨾
  NumberKit.emitW 1 (MultiTapeTM.frame pw) ⨾ frmN 1 17 B ⨾ keepP [1,2]

theorem fetch_flags (pw : Word) (B : ℕ) : (fetchP pw B).LoopFree ∧ (fetchP pw B).CoinFree :=
  ⟨⟨trivial,lf_rdN ..,lf_rdN ..,lf_rdN ..,DHM.lf_emitW ..,lf_frmN ..,lf_keepP _⟩,
   cf_seq2 rfl (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_rdN ..)
     (cf_seq2 (NumberKit.coinFree_emitW ..) (cf_seq2 (cf_frmN ..) (cf_keepP _))))))⟩

theorem fetch_law (p : Params) (B : ℕ) (s : Word × Log) (hb : (stateWord s).length≤B) :
    (fetchP (paramsWord p) B).run (lv [] (stateWord s)) = lv (view p s.1) (stateWord s) := by
  let a := false :: pairLog s.2
  let b := cipherLog s.2
  have he : stateWord s=MultiTapeTM.frame a ++ (MultiTapeTM.frame b ++ (MultiTapeTM.frame s.1 ++ [])) := rfl
  have hlen := hb
  rw [he] at hlen
  simp only [List.length_append,length_frame,List.length_nil] at hlen
  simp only [fetchP,run_seq,run_prim,Prim.apply]
  rw [run_rdN (o:=18) (x:=14) (d:=16) (by decide) (by decide) (by decide) a (MultiTapeTM.frame b ++ (MultiTapeTM.frame s.1 ++ [])) _ _
    (by simpa [lv] using he) (by simp [lv]) (by omega),
    run_rdN (o:=15) (x:=14) (d:=16) (by decide) (by decide) (by decide) b (MultiTapeTM.frame s.1 ++ []) _ _
    (by simp) (by simp [lv]) (by omega),
    run_rdN (o:=17) (x:=14) (d:=16) (by decide) (by decide) (by decide) s.1 [] _ _
    (by simp) (by simp [lv]) (by omega),NumberKit.run_emitW,
    run_frmN (o:=1) (a:=17) (by decide) _ _ (by simp [lv];omega)]
  funext i
  rw [run_keepP]
  by_cases h1 : i=1
  · subst i;simp [lv,view,encodeTuple_cons,encodeTuple_nil]
  · by_cases h2 : i=2
    · subst i;simp [lv]
    · simp [lv,h1,h2]

noncomputable def fetch (M : Machine) (p : Params) (B : ℕ) :=
  fwdF (HybridRelay.viewM M (fetchP (paramsWord p) B))
    (timeBoundT (fetchP (paramsWord p) B) (fun _ => B))

theorem fetch_runs {S : Type} (M : Machine) (p : Params) (D T C Q : ℕ) (single : Bool)
    (O : Fin 2 × Word → StateT S PMF Word) (w : Word) (s : Word × Log)
    (hs : invariant D T C Q s) :
    Relay.FwdRuns O (fetch M p (storeCap D T C Q)) (Inline.layout w [] (stateWord s))
      (fun t => (joint p D T single O ((Fin.last 2).castSucc,w) (s,t)).map fun r =>
        (Inline.layout w r.1 (stateWord r.2.1),r.2.2)) := by
  let B := storeCap D T C Q
  let P := fetchP (paramsWord p) B
  have hb := fit_store D T C Q s hs
  have h := HybridRelay.atView M P (fetch_flags ..).1 (fetch_flags ..).2 B w (lv [] (stateWord s))
    (fits_lv (by simp) hb)
  have sf : SRuns (HybridRelay.viewM M P) (timeBoundT P (fun _ => B))
      (fun z => z=G M w (lv [] (stateWord s))) (fun _ => pure (G M w (P.run (lv [] (stateWord s))))) := by
    rintro _ rfl;exact h
  have hh := fwdRuns_of_sruns O _ _ sf _ rfl
  simpa only [fetch,B,P,fetch_law p _ s hb,←layout_G,ProbOracleComp.runWith_pure,joint,dispatch,
    Fin.lastCases_castSucc,Fin.lastCases_last,PMF.pure_map] using hh

theorem fetch_count (pw : Word) (B : ℕ) : pcount (fetchP pw B) ≤ 42*B+2*pw.length+100 := by
  have h := pcount_keepP [1,2]
  simp [fetchP,pcount,pcount_rdN,pcount_frmN,DHM.pcount_emitW,length_frame];omega

end Foundations.PKE.HeaderDriver
