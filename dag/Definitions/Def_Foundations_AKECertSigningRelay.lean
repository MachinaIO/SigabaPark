import Definitions.Def_Foundations_AKECertJournalPort
import Definitions.Def_Foundations_RejectionForward

/-! # The native AKE1 certificate-signing call
A six-tape routine sends the runtime payload once to the selected external
signing channel. Its return tape holds the actual certificate, and its
private tape retains every submitted payload and matching signature.
-/
namespace Foundations.AKECertSigningRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open AKEPartner AKEOneFlows AKEOneSessions AKECAOracle AKECertJournalPort
open MultiTapeTM (frame)

def finish (Q L : ℕ) : Prog 6 :=
  .prim (.clear 4) ⨾ .prim (.copy 5 0) ⨾ frmN 2 5 Q ⨾ .prim (.copy 5 3) ⨾ frmN 2 5 L ⨾
    .prim (.copy 1 0) ⨾ frmN 1 3 L

theorem shapes (Q L : ℕ) : (finish Q L).LoopFree ∧ (finish Q L).CoinFree := by
  have a := cf_frmN (2:Fin 6) 5 Q
  have b := cf_frmN (2:Fin 6) 5 L
  have c := cf_frmN (1:Fin 6) 3 L
  simp only [CoinFree] at *
  exact ⟨⟨trivial,trivial,lf_frmN ..,trivial,lf_frmN ..,trivial,lf_frmN ..⟩,by simp [finish,coinFreeB,a,b,c]⟩

theorem write (Q L : ℕ) (q tag st : W) (hq : q.length≤Q) (hl : tag.length≤L) :
    (finish Q L).run (Function.update (RejectionForward.staged q st q L) 3 tag)=
      Inline.layout (m:=3) q (q++frame tag) (st++frame q++frame tag) := by
  simp only [finish,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=2) (a:=5) (by decide) Q _ (by exact hq)]
  rw [run_frmN (o:=2) (a:=5) (by decide) _ _ (by simpa using hl)]
  rw [run_frmN (o:=1) (a:=3) (by decide) _ _ (by simpa using hl)]
  funext i;fin_cases i <;> simp [RejectionForward.staged,Inline.layout]

def cap (Q L B : ℕ) := 2*Q+2*L+B+3
noncomputable def clock (Q L B : ℕ) :=
  (RejectionForward.prepare Q L).timeBoundT (fun _ => cap Q L B)+queryTime Q L+
    (finish Q L).timeBoundT (fun _ => cap Q L B)
noncomputable def routine {ops : ℕ} (op : Fin ops) (Q L B : ℕ) :=
  seqQ (.prog (RejectionForward.prepare Q L)) op RejectionForward.ports (.prog (finish Q L)) (clock Q L B)

theorem run {ops : ℕ} {S : Type} (O : Fin ops × W → StateT S PMF W) (op : Fin ops) (Q L B : ℕ)
    (q st : W) (hq : q.length≤Q) (hs : st.length≤B) :
    Relay.FwdRuns O (routine op Q L B) (Inline.layout (m:=3) q [] st)
      (fun u => (O (op,q) u).map (fun r =>
        (Inline.layout q (q++frame (r.1.take L)) (st++frame q++frame (r.1.take L)),r.2))) := by
  let P := RejectionForward.prepare Q L
  let v := Inline.layout (m:=3) q [] st
  let z := RejectionForward.staged q st q L
  have prep : (XProg.prog P).law v=PMF.pure z := by
    rw [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (RejectionForward.prep_cf ..),ProbComp.eval_pure]
    exact congrArg PMF.pure (RejectionForward.run_prepare Q L q st hq)
  have one (a : Store 6) (ha : a∈((XProg.prog P).law v).support) : a=z := by simpa [prep] using ha
  have h := fwdRuns_seq_query O (.prog P) (wf_of_lf _ (RejectionForward.prep_lf ..))
    (fun _ => cap Q L B) op RejectionForward.ports L Q (fun _ => q) (.prog (finish Q L))
    (wf_of_lf _ (shapes ..).1) (fun _ => cap Q L B) v
    (by intro i;fin_cases i <;> simp [v,Inline.layout,cap] <;> omega)
    (by intro a ha;rw [one a ha];exact ⟨rfl,hq,rfl,rfl⟩)
    (by intro a ha w hw i;rw [one a ha];fin_cases i <;>
        simp [z,RejectionForward.staged,RejectionForward.ports,tOut,Inline.layout,cap] <;> omega)
  convert h using 1 <;> try rfl
  funext u
  rw [prep,PMF.pure_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r _
  simp only [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (shapes ..).2,ProbComp.eval_pure,PMF.pure_map,
    Function.comp_apply]
  rw [show RejectionForward.ports tOut=(3:Fin 6) from rfl,write Q L q (r.1.take L) st hq (List.length_take_le ..)]

theorem registration (g : Config) (pk sk : W) (Q B : ℕ) (u : Public) (j : Journal)
    (width : (payload u).length≤Q) (space : (journal j).length≤B) (ok : Signature.IsMsg g.a (payload u)) :
    Relay.FwdRuns (AKENativeCA.ports g pk sk) (routine 0 Q (g.CA.machine Signature.Alg.sign).time B)
      (Inline.layout (m:=3) (payload u) [] (journal j))
      (fun remote => (Signature.sign g.a g.CA sk (payload u)).map (fun tag =>
        (Inline.layout (payload u) (certWord ⟨u,tag⟩) (journal (j++[(payload u,tag)])),remote++[(payload u,tag)]))) := by
  convert run (AKENativeCA.ports g pk sk) 0 Q (g.CA.machine Signature.Alg.sign).time B _ _ width space using 1
  funext remote
  rw [AKENativeCA.signing]
  simp only [Signature.signOracle,ok,Option.all_none,and_self,ite_true,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro tag ht
  have len := SigChallengeIDSigningRelay.sig_len _ _ _ _ _ ht
  simp [List.take_of_length_le len,journal,payload,certWord,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

end Foundations.AKECertSigningRelay
