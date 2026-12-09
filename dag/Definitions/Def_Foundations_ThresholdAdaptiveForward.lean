import Definitions.Def_Foundations_RejectionBudget

/-! # A compiled ordinary-host call preserving the threshold continuation -/
set_option maxHeartbeats 2000000
namespace Foundations.ThresholdAdaptiveForward
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionForward (prepCount cap work)
abbrev Word := List Bool

def ports : Fin 3 ↪ Fin 42 := ⟨fun i => ⟨3+i.val,by omega⟩,by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; change 3+i.val=3+j.val at this;omega⟩

def prepare (Q L : ℕ) : Prog 42 :=
  .prim (.copy 5 0) ⨾ frmN 4 5 Q ⨾ NumberKit.emitW 4 (List.replicate L true)

def staged (q log request : List Bool) (L : ℕ) : Store 42 :=
  Function.update (Inline.layout (m := 39) q [] log) 4
    (MultiTapeTM.frame request ++ List.replicate L true)

theorem prep_lf (Q L : ℕ) : (prepare Q L).LoopFree :=
  ⟨trivial, lf_frmN .., DHM.lf_emitW ..⟩
theorem prep_cf (Q L : ℕ) : (prepare Q L).CoinFree := by
  have hf := cf_frmN (4 : Fin 42) 5 Q
  have he := NumberKit.coinFree_emitW (4 : Fin 42) (List.replicate L true)
  simpa [prepare,Prog.CoinFree,coinFreeB] using And.intro hf he
theorem run_prepare (Q L : ℕ) (q log : List Bool) (hq : q.length ≤ Q) :
    (prepare Q L).run (Inline.layout (m := 39) q [] log) = staged q log q L := by
  simp only [prepare,run_seq,run_prim]
  rw [run_frmN (by decide) _ _ (by simpa [Prim.apply,Inline.layout] using hq),NumberKit.run_emitW]
  funext i
  fin_cases i <;> simp [staged,Inline.layout,Prim.apply]

def finish : Prog 42 := .prim (.copy 1 3) ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)
theorem finish_loop : finish.LoopFree := by simp [finish,LoopFree]
theorem finish_coin : finish.CoinFree := rfl

theorem finish_run (q s : Word) (L : ℕ) (a : Word) :
    finish.run (Function.update (staged q s q L) 3 a) = Inline.layout (m:=39) q a s := by
  funext i
  fin_cases i <;> simp [finish,staged,run_seq,run_prim,Prim.apply,Inline.layout]

noncomputable def routine {ops : ℕ} (op : Fin ops) (Q L B : ℕ) :=
  seqQ (.prog (prepare Q L)) op ports (.prog finish)
    ((prepare Q L).timeBoundT (fun _ => cap Q L B) + queryTime Q L + finish.timeBoundT (fun _ => cap Q L B))

theorem runs {ops : ℕ} {σ : Type} (O : Fin ops × Word → StateT σ PMF Word) (op : Fin ops)
    (Q L B : ℕ) (q s : Word) (hq : q.length ≤ Q) (hs : s.length ≤ B) :
    Relay.FwdRuns O (routine op Q L B) (Inline.layout (m:=39) q [] s)
      (fun u => (O (op,q) u).map (fun y => (Inline.layout q (y.1.take L) s,y.2))) := by
  let v := Inline.layout (m:=39) q [] s
  let z := staged q s q L
  have pre : (XProg.prog (prepare Q L)).law v = PMF.pure z := by
    simp [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ (prep_cf ..),v,z,run_prepare _ _ _ _ hq]
  have fit : Fits v (fun _ => cap Q L B) := by
    intro i; fin_cases i <;> simp [v,Inline.layout,cap] <;> omega
  have mid (v' : Store 42) (h : v' ∈ ((XProg.prog (prepare Q L)).law v).support) : v'=z := by simpa [pre] using h
  have f := fwdRuns_seq_query O (.prog (prepare Q L)) (wf_of_lf _ (prep_lf ..))
    (fun _ => cap Q L B) op ports L Q (fun _ => q) (.prog finish) (wf_of_lf _ finish_loop)
    (fun _ => cap Q L B) v fit
    (by intro v' hv;rw [mid v' hv]; exact ⟨rfl,hq,rfl,rfl⟩)
    (by intro v' hv w hw i;rw [mid v' hv,show ports tOut=(3:Fin 42) by rfl];fin_cases i <;>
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
  have h1 : (prepare Q L).pcount=prepCount Q L := by simp [prepare,prepCount,pcount,pcount_frmN,DHM.pcount_emitW];omega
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

end Foundations.ThresholdAdaptiveForward
