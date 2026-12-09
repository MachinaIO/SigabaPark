import Definitions.Def_Foundations_RejectionBudget

/-! # A compiled ordinary-host call preserving the threshold continuation -/
namespace Foundations.ThresholdForwardCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionForward (prepare ports staged prepCount prep_lf prep_cf cap work)
abbrev Word := List Bool

def finish : Prog 6 := .prim (.copy 1 3) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)
theorem finish_loop : finish.LoopFree := by simp [finish,LoopFree]
theorem finish_coin : finish.CoinFree := rfl

theorem finish_run (q s : Word) (L : ℕ) (a : Word) :
    finish.run (Function.update (staged q s q L) 3 a) = Inline.layout (m:=3) q a s := by
  funext i
  fin_cases i <;> simp [finish,staged,run_seq,run_prim,Prim.apply,Inline.layout]

noncomputable def routine {ops : ℕ} (op : Fin ops) (Q L B : ℕ) :=
  seqQ (.prog (prepare Q L)) op ports (.prog finish)
    ((prepare Q L).timeBoundT (fun _ => cap Q L B) + queryTime Q L + finish.timeBoundT (fun _ => cap Q L B))

theorem runs {ops : ℕ} {σ : Type} (O : Fin ops × Word → StateT σ PMF Word) (op : Fin ops)
    (Q L B : ℕ) (q s : Word) (hq : q.length ≤ Q) (hs : s.length ≤ B) :
    Relay.FwdRuns O (routine op Q L B) (Inline.layout (m:=3) q [] s)
      (fun u => (O (op,q) u).map (fun y => (Inline.layout q (y.1.take L) s,y.2))) := by
  let v := Inline.layout (m:=3) q [] s
  let z := staged q s q L
  have pre : (XProg.prog (prepare Q L)).law v = PMF.pure z := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (prep_cf ..),v,z,RejectionForward.run_prepare _ _ _ _ hq]
  have fit : Fits v (fun _ => cap Q L B) := by
    intro i; fin_cases i <;> simp [v,Inline.layout,cap] <;> omega
  have mid (v' : Store 6) (h : v' ∈ ((XProg.prog (prepare Q L)).law v).support) : v'=z := by simpa [pre] using h
  have f := fwdRuns_seq_query O (.prog (prepare Q L)) (wf_of_lf _ (prep_lf ..))
    (fun _ => cap Q L B) op ports L Q (fun _ => q) (.prog finish) (wf_of_lf _ finish_loop)
    (fun _ => cap Q L B) v fit
    (by intro v' hv;rw [mid v' hv]; exact ⟨rfl,hq,rfl,rfl⟩)
    (by intro v' hv w hw i;rw [mid v' hv];fin_cases i <;>
        simp [z,staged,ports,tOut,Inline.layout,cap,MultiTapeTM.length_frame] <;> omega)
  change Relay.FwdRuns O _ v _
  convert f using 1 <;> try rfl
  funext u
  rw [pre,PMF.pure_bind,← PMF.bind_pure_comp]
  apply congrArg
  funext y
  have port : ports tOut=3 := rfl
  simp [Function.comp_def,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ finish_coin,z,port,finish_run]

theorem resources {ops : ℕ} (op : Fin ops) (Q L B : ℕ) :
    (routine op Q L B).time ≤ work (prepCount Q L) (cap Q L B) + queryTime Q L + work 3 (cap Q L B) ∧
      Fintype.card (routine op Q L B).State ≤ 60*(prepCount Q L+3)+12 := by
  have h1 := (RejectionForward.pcounts Q L B).1
  have h2 : finish.pcount=3 := rfl
  constructor
  · change _ + queryTime Q L + finish.timeBoundT _ ≤ _
    have hp := timeBoundT_le_pcount _ (prep_lf Q L) (fun _ => cap Q L B) (fun _ => le_refl _)
    have hs := timeBoundT_le_pcount _ finish_loop (fun _ => cap Q L B) (fun _ => le_refl _)
    rw [h1] at hp;rw [h2] at hs
    unfold work;omega
  · rw [routine,states_seqQ]
    change (prepare Q L).size + 12 + finish.size ≤ _
    have hp := DHM.size_le_of_loopFree (prep_lf Q L)
    have hs := DHM.size_le_of_loopFree finish_loop
    rw [h1] at hp;rw [h2] at hs;omega

end Foundations.ThresholdForwardCall
