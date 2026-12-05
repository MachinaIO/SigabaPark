import Definitions.Def_Foundations_SigChallengeIDProverOpenPort

/-! # Native allocation in the verifier journal

The journal stores the framed unary number of allocated slots and their
ordered entries, retaining closed positions. An enabled verifier opening
samples a fresh challenge on the machine's coin tape, writes it and the phase
into a live row, increments the count and returns the same challenge.
-/
namespace Foundations.SigChallengeIDVerifierJournal
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GlueP MRoutine
open SigChallengeIDControlPorts (W port)
open SigChallengeIDSlotOpening (bank)
open MultiTapeTM (frame)
abbrev Row := Option (W × Bool)
def row : Row → W
  | none => [false]
  | some (c,b) => true::b::frame c
def journal (xs : List Row) : W := frame (unary xs.length) ++ xs.flatMap row

def prefixP (B : ℕ) : Prog 6 :=
  .prim (.copy 3 2) ⨾ rdN 5 3 4 (B+1) ⨾ .prim (.clear 3) ⨾ frmN 1 5 B

def saveP (phase : Bool) (n : ℕ) : Prog 6 :=
  .prim (.cons 2 true) ⨾ .prim (.cons 2 true) ⨾ .prim (.snoc 2 true) ⨾ .prim (.snoc 2 phase) ⨾
    .prim (.copy 3 4) ⨾ frmN 1 3 n ⨾ frmN 2 4 n

def program (phase : Bool) (n B : ℕ) : Prog 6 := prefixP B ⨾ coinsL 4 5 n ⨾ saveP phase n

theorem prefix_shape (B : ℕ) : (prefixP B).LoopFree ∧ (prefixP B).CoinFree := by
  have a := cf_rdN (5:Fin 6) 3 4 (B+1)
  have b := cf_frmN (1:Fin 6) 5 B
  refine ⟨⟨trivial,lf_rdN ..,trivial,lf_frmN ..⟩,?_⟩
  simp only [CoinFree] at *
  simp [prefixP,coinFreeB, *]

theorem save_shape (b : Bool) (n : ℕ) : (saveP b n).LoopFree ∧ (saveP b n).CoinFree := by
  have a := cf_frmN (1:Fin 6) 3 n
  have h := cf_frmN (2:Fin 6) 4 n
  refine ⟨⟨trivial,trivial,trivial,trivial,trivial,lf_frmN ..,lf_frmN ..⟩,?_⟩
  simp only [CoinFree] at *
  simp [saveP,coinFreeB, *]

theorem prefix_run (B : ℕ) (q : W) (xs : List Row) (hs : xs.length≤B) :
    (prefixP B).run (bank q [] (journal xs))=bank q (frame (unary xs.length)) (journal xs) := by
  simp only [prefixP,run_seq,run_prim,Prim.apply]
  rw [run_rdN (o:=5) (x:=3) (d:=4) (by decide) (by decide) (by decide) (unary xs.length) (xs.flatMap row) _ _
    (by simp [bank,SigChallengeIDControlPorts.tapes,Inline.layout,journal]) (by rfl) (by simp [unary];omega)]
  rw [run_frmN (by decide) _ _ (by simpa [bank,SigChallengeIDControlPorts.tapes,Inline.layout,unary] using hs)]
  funext i;fin_cases i <;> simp [bank,SigChallengeIDControlPorts.tapes,Inline.layout]

theorem save_run (b : Bool) (n : ℕ) (q c : W) (xs : List Row) (hc : c.length≤n) :
    (saveP b n).run (Function.update (bank q (frame (unary xs.length)) (journal xs)) 4 c)=
      bank q (encodeTuple [unary xs.length,c]) (journal (xs++[some (c,b)])) := by
  simp only [saveP,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=1) (a:=3) (by decide) _ _ (by simpa using hc),run_frmN (o:=2) (a:=4) (by decide) _ _ (by simpa using hc)]
  funext i;fin_cases i <;> simp [bank,SigChallengeIDControlPorts.tapes,Inline.layout,journal,row,
    encodeTuple_cons,encodeTuple_nil,frame,unary,List.replicate_succ,List.append_assoc]

theorem law (b : Bool) (n B : ℕ) (q : W) (xs : List Row) (hs : xs.length≤B) :
    (program b n B).law (bank q [] (journal xs))=(uniformWord n).map
      (fun c => bank q (encodeTuple [unary xs.length,c]) (journal (xs++[some (c,b)]))) := by
  rw [program,law_seq,law_eq_run_of_coinFree _ (prefix_shape B).2,prefix_run _ _ _ hs,PMF.pure_bind,
    law_seq,law_coinsL (by decide) _ _ (by rfl),PMF.bind_map]
  change (uniformWord n).bind _=_
  rw [show (uniformWord n).map (fun c => bank q (encodeTuple [unary xs.length,c]) (journal (xs++[some (c,b)]))) =
    (uniformWord n).bind (fun c => PMF.pure (bank q (encodeTuple [unary xs.length,c]) (journal (xs++[some (c,b)])))) from rfl]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [Function.comp_apply,law_eq_run_of_coinFree _ (save_shape b n).2]
  exact congrArg PMF.pure (save_run b n q c xs (BitString.length_of_mem_support_uniformList hc).le)

theorem shape (b : Bool) (n B : ℕ) : (program b n B).LoopFree :=
  ⟨(prefix_shape B).1,lf_coinsL ..,(save_shape b n).1⟩

theorem size (b : Bool) (n B : ℕ) : (program b n B).pcount≤32*(B+n+2) := by
  simp [program,prefixP,saveP,pcount,pcount_rdN,pcount_frmN,pcount_coinsL];omega

theorem forwards {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W)
    (b : Bool) (n B T : ℕ) (q : W) (xs : List Row) (hs : xs.length≤B) (hq : q.length≤T)
    (ht : (journal xs).length≤T) :
    Relay.FwdRuns O (port ops (program b n B) T) (bank q [] (journal xs))
      (fun u => (uniformWord n).map fun c => (bank q (encodeTuple [unary xs.length,c]) (journal (xs++[some (c,b)])),u)) := by
  let P := program b n B
  let v := bank q [] (journal xs)
  have fit : Fits v (fun _ => T) := by intro i;fin_cases i <;> simp_all [v,bank,SigChallengeIDControlPorts.tapes,Inline.layout]
  have h := SRuns.lift (ops':=ops) (srunsProg (.prog P) (wf_of_lf _ (shape ..)) (fun _ => T))
  have cert := h.mono (show (XProg.prog P).timeBoundT (fun _ => T)≤RejectionForward.work P.pcount T from
    timeBoundT_le_pcount P (shape ..) _ (fun _ => le_refl T)) (P':=fun x => x=v) (fun _ e => e ▸ fit)
  have hh := fwdRuns_of_sruns O _ _ cert v rfl
  have eq := law b n B q xs hs
  unfold Prog.law at eq
  simpa only [port,XProg.denote,ProbOracleComp.runWith_sample,P,v,eq,PMF.map_comp,Function.comp_def] using hh

end Foundations.SigChallengeIDVerifierJournal
