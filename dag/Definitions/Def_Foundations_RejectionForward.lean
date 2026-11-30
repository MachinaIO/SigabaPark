import Definitions.Def_Foundations_RejectionTape
import SigabaNeoStd.Machines.Prog.Lookup

/-! The admitted CPA encryption path in the rejection simulation (Boneh–Shoup
Theorem 9.1). Forward the complete left-or-right request once and prepend the
response to the private framed history, even when the response is empty. -/

namespace Foundations.RejectionForward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM

def ports : Fin 3 ↪ Fin 6 := ⟨Fin.natAdd 3, Fin.natAdd_injective _ _⟩

def prepare (Q L : ℕ) : Prog 6 :=
  .prim (.copy 5 0) ⨾ frmN 4 5 Q ⨾ NumberKit.emitW 4 (List.replicate L true)

def save (L B : ℕ) : Prog 6 :=
  .prim (.copy 1 3) ⨾ .prim (.clear 4) ⨾ frmN 4 3 L ⨾
    appendP 4 2 B ⨾ .prim (.copy 2 4) ⨾ .prim (.clear 4)

def staged (q log request : List Bool) (L : ℕ) : Store 6 :=
  Function.update (Inline.layout (m := 3) q [] log) 4
    (MultiTapeTM.frame request ++ List.replicate L true)

theorem prep_lf (Q L : ℕ) : (prepare Q L).LoopFree :=
  ⟨trivial, lf_frmN .., DHM.lf_emitW ..⟩
theorem save_lf (L B : ℕ) : (save L B).LoopFree :=
  ⟨trivial,trivial,lf_frmN ..,loopFree_appendP ..,trivial,trivial⟩

theorem prep_cf (Q L : ℕ) : (prepare Q L).CoinFree := by
  have hf := cf_frmN (4 : Fin 6) 5 Q
  have he := NumberKit.coinFree_emitW (4 : Fin 6) (List.replicate L true)
  simpa [prepare,Prog.CoinFree,coinFreeB] using And.intro hf he
theorem save_cf (L B : ℕ) : (save L B).CoinFree := by
  have hf := cf_frmN (4 : Fin 6) 3 L
  have ha := coinFree_appendP (4 : Fin 6) 2 B
  simpa [save,Prog.CoinFree,coinFreeB] using And.intro hf ha

theorem run_prepare (Q L : ℕ) (q log : List Bool) (hq : q.length ≤ Q) :
    (prepare Q L).run (Inline.layout (m := 3) q [] log) = staged q log q L := by
  simp only [prepare,run_seq,run_prim]
  rw [run_frmN (by decide) _ _ (by simpa [Prim.apply,Inline.layout] using hq),NumberKit.run_emitW]
  funext i
  fin_cases i <;> simp [staged,Inline.layout,Prim.apply]

theorem run_save (Q L B : ℕ) (q log request c : List Bool) (hc : c.length ≤ L) (hl : log.length ≤ B) :
    (save L B).run (Function.update (staged q log request Q) 3 c) =
      Inline.layout (m := 3) q c (MultiTapeTM.frame c ++ log) := by
  simp only [save,run_seq,run_prim]
  rw [run_frmN (by decide) _ _ (by simpa [Prim.apply] using hc),run_appendP (by decide)]
  funext i
  fin_cases i <;> simp [staged,Inline.layout,Prim.apply,List.take_of_length_le hl,List.drop_eq_nil_of_le hl]

def cap (Q L B : ℕ) : ℕ := 2*Q+2*L+B+2

noncomputable def clock (Q L B : ℕ) : ℕ :=
  (prepare Q L).timeBoundT (fun _ => cap Q L B) + queryTime Q L +
    (save L B).timeBoundT (fun _ => cap Q L B)

noncomputable def routine (Q L B : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (prepare Q L)) 0 ports (.prog (save L B)) (clock Q L B)

/-- Common forwarding law for any explicitly compiled request-preparation phase.
The input can be a full CPA query or a CI query carrying one selected plaintext. -/
theorem forwardLaw {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (Q L B : ℕ) (q request : List Bool) (cs : List (List Bool))
    (pre : Prog 6) (hpre : pre.LoopFree) (hcf : pre.CoinFree)
    (hrun : pre.run (Inline.layout (m := 3) q [] (encodeTuple cs)) =
      staged q (encodeTuple cs) request L)
    (hq : q.length ≤ Q) (hreq : request.length ≤ Q) (hlog : (encodeTuple cs).length ≤ B)
    (hc : ∀ u, ∀ r ∈ (O (0,request) u).support, r.1.length ≤ L) :
    Relay.FwdRuns O (seqQ (.prog pre) 0 ports (.prog (save L B))
      (pre.timeBoundT (fun _ => cap Q L B) + queryTime Q L +
        (save L B).timeBoundT (fun _ => cap Q L B))) (Inline.layout (m := 3) q [] (encodeTuple cs))
      (fun u => (O (0,request) u).map fun r => (Inline.layout q r.1 (encodeTuple (r.1 :: cs)),r.2)) := by
  let s := Inline.layout (m := 3) q [] (encodeTuple cs)
  let z := staged q (encodeTuple cs) request L
  have prepLaw : (XProg.prog pre).law s = PMF.pure z := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ hcf,s,z,hrun]
  have fits : Fits s (fun _ => cap Q L B) := by
    intro i; fin_cases i <;> simp [s,Inline.layout,cap] <;> omega
  have midLaw (v : Store 6) (hv : v ∈ ((XProg.prog pre).law s).support) : v = z := by
    simpa [prepLaw] using hv
  have hh := fwdRuns_seq_query O (.prog pre) (wf_of_lf _ hpre)
    (fun _ => cap Q L B) 0 ports L Q (fun _ => request) (.prog (save L B))
    (wf_of_lf _ (save_lf ..)) (fun _ => cap Q L B) s fits
    (by intro v hv; rw [midLaw v hv]; exact ⟨rfl,hreq,rfl,rfl⟩)
    (by
      intro v hv w hw i
      rw [midLaw v hv]
      fin_cases i <;> simp [z,staged,ports,tOut,Inline.layout,cap,MultiTapeTM.length_frame] <;> omega)
  change Relay.FwdRuns O _ s _
  convert hh using 1 <;> try rfl
  funext u
  rw [prepLaw, PMF.pure_bind, ← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  simp only [Function.comp_apply,XProg.law,XProg.denote,
    denote_eq_run_of_coinFree _ (save_cf L B),ProbComp.eval_pure,PMF.pure_map]
  have h := run_save L L B q (encodeTuple cs) request (r.1.take L) (List.length_take_le ..) hlog
  change PMF.pure _ = PMF.pure ((save L B).run (Function.update z 3 (r.1.take L)),r.2)
  rw [h,List.take_of_length_le (hc u r hr)]
  rfl

theorem realizes {σ : Type} (O : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (Q L B : ℕ) (q : List Bool) (cs : List (List Bool)) (hq : q.length ≤ Q)
    (hlog : (encodeTuple cs).length ≤ B)
    (hc : ∀ u, ∀ r ∈ (O (0,q) u).support, r.1.length ≤ L) :
    Relay.FwdRuns O (routine Q L B) (Inline.layout (m := 3) q [] (encodeTuple cs))
      (fun u => (O (0,q) u).map fun r => (Inline.layout q r.1 (encodeTuple (r.1 :: cs)),r.2)) :=
  forwardLaw O Q L B q q cs (prepare Q L) (prep_lf ..) (prep_cf ..)
    (run_prepare _ _ _ _ hq) hq hq hlog hc

end Foundations.RejectionForward
