import Definitions.Def_Foundations_RejectionForward
import Definitions.Def_Foundations_EncodedPRF

/-! Deterministic query translation with an explicit forwarding tape machine. The
encoder uses tape 5 for its output and restores all other tapes. The wrapper frames
its output, makes one host query, and returns the answer while preserving host state. -/
namespace Foundations.EncodedPRFForward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionForward (ports)
abbrev W := List Bool
abbrev initial (q : W) := Inline.layout (m := 3) q [] []

def clean (P : Prog 6) (e : W → W) (T : ℕ) : Prop :=
  ∀ q : W, q.length ≤ T → P.run (initial q) = Function.update (initial q) 5 (e q)

def prepare (P : Prog 6) (B L : ℕ) : Prog 6 :=
  P ⨾ frmN 4 5 B ⨾ NumberKit.emitW 4 (List.replicate L true)

def post : Prog 6 := .prim (.copy 1 3) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)

def cap (T B L : ℕ) := T+2*B+L+2

noncomputable def clock (P : Prog 6) (T B L : ℕ) :=
  (prepare P B L).timeBoundT (fun _ => cap T B L) + queryTime B L +
  post.timeBoundT (fun _ => cap T B L)

noncomputable def handler (P : Prog 6) (T B L : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (prepare P B L)) 0 ports (.prog post) (clock P T B L)

theorem shape (P : Prog 6) (B L : ℕ) (hl : P.LoopFree) (hc : P.CoinFree) :
    (prepare P B L).LoopFree ∧ (prepare P B L).CoinFree := by
  refine ⟨⟨hl,lf_frmN ..,DHM.lf_emitW ..⟩,?_⟩
  have h := cf_frmN (4 : Fin 6) 5 B
  have h' := NumberKit.coinFree_emitW (4 : Fin 6) (List.replicate L true)
  simpa [prepare,Prog.CoinFree,Prog.coinFreeB] using And.intro hc (And.intro h h')

theorem law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (P : Prog 6)
    (e : W → W) (T B L : ℕ) (hl : P.LoopFree) (hc : P.CoinFree) (he : clean P e T)
    (q : W) (hq : q.length ≤ T) (hb : (e q).length ≤ B)
    (ho : ∀ u, ∀ r ∈ (O (0,e q) u).support, r.1.length ≤ L) :
    Relay.FwdRuns O (handler P T B L) (initial q)
      (fun u => (O (0,e q) u).map fun r => (Inline.layout q r.1 [],r.2)) := by
  let z := RejectionForward.staged q [] (e q) L
  obtain ⟨lf,cf⟩ := shape P B L hl hc
  have hp : (XProg.prog (prepare P B L)).law (initial q) = PMF.pure z := by
    simp only [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ cf,ProbComp.eval_pure]
    rw [prepare,run_seq,he q hq,run_seq]
    rw [run_frmN (by decide) _ _ (by simpa using hb),NumberKit.run_emitW]
    congr 1
    funext i
    fin_cases i <;> simp [z,RejectionForward.staged,Inline.layout]
  have hm (v : Store 6) (hv : v ∈ ((XProg.prog (prepare P B L)).law (initial q)).support) :
      v = z := by simpa [hp] using hv
  have h := fwdRuns_seq_query O (.prog (prepare P B L)) (wf_of_lf _ lf)
    (fun _ => cap T B L) 0 ports L B (fun _ => e q) (.prog post)
    (wf_of_lf _ ⟨trivial,trivial,trivial⟩) (fun _ => cap T B L) (initial q)
    (by intro i; fin_cases i <;> simp [Inline.layout,cap] <;> omega)
    (by intro v hv; rw [hm v hv]; exact ⟨rfl,hb,rfl,rfl⟩)
    (by intro v hv w hw i; rw [hm v hv]; fin_cases i <;>
        simp [z,RejectionForward.staged,ports,tOut,Inline.layout,cap,MultiTapeTM.length_frame] <;> omega)
  convert h using 1 <;> try rfl
  funext u
  rw [hp,PMF.pure_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have cf' : post.CoinFree := rfl
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ cf',
    ProbComp.eval_pure,PMF.pure_map,List.take_of_length_le (ho u r hr)]
  congr 2
  funext i
  fin_cases i <;> simp [post,run_seq,run_prim,Prim.apply,z,RejectionForward.staged,Inline.layout,ports,tOut]

noncomputable def reduction (P : Prog 6) (A : Machine 1) (B L : ℕ) : Machine 1 :=
  InlineFwd.fwdMachine (fun _ => handler P A.time B L) A [] (clock P A.time B L) L

noncomputable def joined {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (e : W → W) :
    Fin 1 × W → StateT (Unit × σ) PMF W :=
  fun q s => (O (0,e q.2) s.2).map fun r => (r.1,(),r.2)

theorem machine_law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (P : Prog 6) (e : W → W)
    (A : Machine 1) (B L : ℕ) (hl : P.LoopFree) (hc : P.CoinFree) (he : clean P e A.time)
    (hb : ∀ q : W, q.length ≤ A.time → (e q).length ≤ B)
    (ho : ∀ q u, ∀ r ∈ (O (0,e q) u).support, r.1.length ≤ L) (x : W) (u : σ) :
    (reduction P A B L).runWith O x u =
      (A.runWith (joined O e) x ((),u)).map fun r => (r.1,r.2.2) := by
  unfold reduction
  apply InlineFwd.runWith_fwdMachine _ _ _ _ _ O (fun _ => []) (fun _ => True)
    (joined O e) (fun _ => le_rfl) _ _ () trivial rfl
  · intro o q s hq _
    simpa [joined,PMF.map_comp,Function.comp_def] using law O P e A.time B L hl hc he q hq (hb q hq) (ho q)
  · intro o q s t _ _ r hr
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact ⟨trivial,ho q t z hz⟩

end Foundations.EncodedPRFForward
