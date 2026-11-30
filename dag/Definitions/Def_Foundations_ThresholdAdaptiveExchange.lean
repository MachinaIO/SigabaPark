import Definitions.Def_Foundations_ThresholdAdaptiveMachine

/-! The GS partial-decryption port forwards the exact query before computing
new replies locally from the ordinary answer. Host state changes survive
that arithmetic. The ordinary answer is read up to its public cap. -/
namespace Foundations.ThresholdAdaptiveExchange
open SigabaNeo SigabaNeo.Tape Prog Cslib Turing MRoutine ElGamalM ThresholdAdaptiveForward
open RejectionForward (prepCount cap work)

noncomputable def channel {ops : ℕ} (op : Fin ops) (Q L B : ℕ) (post : XProg 42) :=
  let n := cap Q L B
  seqQ (.prog (prepare Q L)) op ports post
    ((XProg.prog (prepare Q L)).timeBoundT (fun _ => n) + queryTime Q L + post.timeBoundT (fun _ => n))

def received (w s a : List Bool) (L : ℕ) :=
  Function.update (staged w s w L) 3 (a.take L)

theorem law {ops : ℕ} {τ : Type} (host : Fin ops × Word → StateT τ PMF Word)
    (op : Fin ops) (Q L B : ℕ) (post : XProg 42) (hp : post.WF) (w s : Word)
    (hw : w.length≤Q) (hs : s.length≤B) :
    Relay.FwdRuns host (channel op Q L B post) (ThresholdAdaptiveMachine.layout w [] s)
      (fun t => (host (op,w) t).bind fun r => (post.law (received w s r.1 L)).map fun v => (v,r.2)) := by
  let v := ThresholdAdaptiveMachine.layout w [] s
  let z := staged w s w L
  have hpre : (XProg.prog (prepare Q L)).law v=PMF.pure z := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (prep_cf ..),v,z,ThresholdAdaptiveMachine.layout,run_prepare _ _ _ _ hw]
  have mid (v' : Store 42) (h : v'∈((XProg.prog (prepare Q L)).law v).support) : v'=z := by simpa [hpre] using h
  have fit : Fits v (fun _ => cap Q L B) := by
    intro j; simp only [v,ThresholdAdaptiveMachine.layout,Inline.layout];split_ifs <;> simp_all [cap] <;> omega
  have h := fwdRuns_seq_query host (.prog (prepare Q L)) (wf_of_lf _ (prep_lf ..)) (fun _ => cap Q L B)
    op ports L Q (fun _ => w) post hp (fun _ => cap Q L B) v fit
    (by intro v' hv;rw [mid v' hv];exact ⟨rfl,hw,rfl,rfl⟩)
    (by intro v' hv a ha j;rw [mid v' hv,show ports tOut=(3:Fin 42) by rfl]
        simp only [z,staged,Function.update_apply,Inline.layout];split_ifs <;> simp_all [cap,MultiTapeTM.length_frame] <;> omega)
  simpa only [hpre,PMF.pure_bind,show ports tOut=(3:Fin 42) by rfl,received,z,v,channel] using h

theorem resources {ops : ℕ} (op : Fin ops) (Q L B : ℕ) (post : XProg 42) :
    (channel op Q L B post).time ≤ work (prepCount Q L) (cap Q L B)+queryTime Q L+
      post.timeBoundT (fun _ => cap Q L B) ∧
    Fintype.card (channel op Q L B post).State ≤ 60*prepCount Q L+12+post.size := by
  have cnt : (prepare Q L).pcount=prepCount Q L := by
    simp [prepare,prepCount,pcount,pcount_frmN,DHM.pcount_emitW];omega
  have ht := timeBoundT_le_pcount _ (prep_lf Q L) (fun _ => cap Q L B) (fun _ => le_rfl)
  have hs := DHM.size_le_of_loopFree (prep_lf Q L)
  rw [cnt] at ht hs
  refine ⟨Nat.add_le_add_right (Nat.add_le_add_right ht _) _,?_⟩
  rw [channel,states_seqQ];exact Nat.add_le_add_right (Nat.add_le_add_right hs _) _

end Foundations.ThresholdAdaptiveExchange
