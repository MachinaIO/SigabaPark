import Definitions.Def_Foundations_SigmaOrProverCost

/-! A replay job stores frozen prover coins, the old challenge, and the
prefix and suffix of the full challenge tape. A trial redraws exactly one
challenge and delivers both full tapes to the replay processor. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaReplayClosedSplice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ElGamalM SigmaORView
open GQTape ShamirRoot RSAHashWires RSAHashStages SigmaShares MerkleBounds GQCost
abbrev W := List Bool

def job (coins pre old post : W) := encodeTuple [coins,pre,old,post]
def args (coins pre old post fresh : W) := encodeTuple [coins,pre++old++post,pre++fresh++post,old,fresh]
def core (n : ℕ) : Prog 42 :=
  .prim (.copy 6 3) ⨾ .prim (.copy 7 3) ⨾ .prim (.copy 8 4) ⨾ mvL 6 8 n ⨾
  .prim (.copy 8 5) ⨾ mvL 6 8 n ⨾ .prim (.copy 8 1) ⨾ mvL 7 8 n ⨾ mvL 7 5 n ⨾
  frmL 41 (3*n) [2,6,7,4,1]
theorem shape (n : ℕ) : (core n).LoopFree ∧ (core n).CoinFree := by
  refine ⟨⟨trivial,trivial,trivial,lf_mvL ..,trivial,lf_mvL ..,trivial,lf_mvL ..,lf_mvL ..,lf_frmL ..⟩,?_⟩
  simp only [core,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true]
  exact ⟨cf_mvL ..,cf_mvL ..,cf_mvL ..,cf_mvL ..,cf_frmL ..⟩

noncomputable def splice (n : ℕ) := parseM [1,2,3,4,5] (core n) (n+1) (10*n+5)

theorem splice_run (n : ℕ) (coins pre old post fresh : W) (hc : coins.length≤n) (hp : pre.length≤n)
    (ho : old.length≤n) (ht : post.length≤n) (hf : fresh.length≤n) :
    (splice n).run (encodeTuple [fresh,coins,pre,old,post])=PMF.pure (args coins pre old post fresh) := by
  rw [splice,run_parseM _ (by unfold Reserved;decide) _ (shape n).1 (shape n).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl|rfl|rfl <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  simp only [core,run_seq,run_prim,Prim.apply,run_mvL (by decide : (6:Fin 42)≠8),
    run_mvL (by decide : (7:Fin 42)≠8),run_mvL (by decide : (7:Fin 42)≠5)]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl|rfl <;>
      simp [ld,updApp,List.take_of_length_le, *] <;> omega)]
  simp [args,ld,updApp,List.take_of_length_le, *]

-- On raw (already framed) jobs, preserve the whole original word as the suffix.
noncomputable def draw (h j : ℕ) := seq (routeN j [] (tuple [.literal [],.input]))
  (SigmaParallel.stage (Carry.onFirst (SigmaORView.coins h).M (2*j+2)))

noncomputable def trial (h j n : ℕ) (R : Machine) :=
  (draw h j).M.andThenLin ((route [h,j] (.cat (.framed (.reg 0)) (.reg 1))).M.andThenLin ((splice n).andThenLin R))

theorem draw_run (h j : ℕ) (w : W) (hj : w.length=j) :
    (draw h j).M.run w=(uniformWord h).map (fun d => encodeTuple [d,w]) := by
  have dup : (routeN j [] (tuple [.literal [],.input])).M.run w=PMF.pure (encodeTuple [[],w]) := by
    rw [routeN,routing _ _ _ _ hj,eval_tuple];rfl
  rw [draw,followed _ _ _ _ dup]
  change (Carry.onFirst _ _).run _=_
  rw [encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simp [encodeTuple_cons,encodeTuple_nil,Prog.length_frame,hj]),coins_run]
  rfl

theorem run (h j n : ℕ) (R : Machine) (coins pre old post : W) (hj : (job coins pre old post).length=j)
    (hc : coins.length≤n) (hp : pre.length≤n) (ho : old.length≤n) (ht : post.length≤n) (hh : h≤n) :
    (trial h j n R).run (job coins pre old post)=(uniformWord h).bind fun fresh => R.run (args coins pre old post fresh) := by
  rw [trial,Machine.run_andThenLin,draw_run _ _ _ hj,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro d hd
  have len := BitString.length_of_mem_support_uniformList hd
  have routeLaw := route_run [h,j] (.cat (.framed (.reg 0)) (.reg 1)) [d,job coins pre old post] (by simp [len,hj])
  have eq : (route [h,j] (.cat (.framed (.reg 0)) (.reg 1))).M.run (encodeTuple [d,job coins pre old post])=
      PMF.pure (encodeTuple [d,coins,pre,old,post]) := by simpa [eval,job,frame_id,encodeTuple_cons] using routeLaw
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin,eq,PMF.pure_bind,Machine.run_andThenLin,splice_run _ _ _ _ _ _ hc hp ho ht (len.le.trans hh),PMF.pure_bind]

structure Input where
  h : ℕ
  j : ℕ
  n : ℕ
  R : Machine
def size (i : Input) := i.h+i.j+i.n+i.R.cost
abbrev P := Poly size

theorem uniform : ∃ C d : ℕ,∀ i : Input,(trial i.h i.j i.n i.R).cost≤C*(size i+1)^d := by
  have h : P Input.h := linear (fun i => by unfold size;omega)
  have j : P Input.j := linear (fun i => by unfold size;omega)
  have n : P Input.n := linear (fun i => by unfold size;omega)
  have r : P (fun i => i.R.cost) := linear (fun i => by unfold size;omega)
  have coinsP : P (fun i => (SigmaORView.coins i.h).bound) :=
    (MerkleBounds.const KM).mul ((((MerkleBounds.const 3).mul h).add (MerkleBounds.const 2)).pow 2)
  have coinCost : P (fun i => (SigmaORView.coins i.h).M.cost) := coinsP.of_le (fun i => Stage.cost _)
  have carry : P (fun i => (Carry.onFirst (SigmaORView.coins i.h).M (2*i.j+2)).cost) := by
    apply Poly.of_le _ (fun i => Carry.cost_onFirst_le ..)
    unfold Carry.onFirstFactor
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have w : P (fun i => width i.j [] (tuple [.literal [],.input])) := by
    simp only [width,tuple,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have drawP : P (fun i => (draw i.h i.j).bound) := sqStage (wire j w) carry
  have rtP : P (fun i => (route [i.h,i.j] (.cat (.framed (.reg 0)) (.reg 1))).bound) := by
    apply rt
    all_goals simp only [width,bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  have spliceP : P (fun i => (splice i.n).cost) := by
    apply Poly.of_le _ (fun i : Input => cost_parseM_le [1,2,3,4,5] (shape i.n).1 (i.n+1) (10*i.n+5))
    simp only [core,pcount,pcount_mvL,pcount_frmL,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul | apply Poly.pow
  have chain {a b : Input → Machine} (ha : P (fun i => (a i).cost)) (hb : P (fun i => (b i).cost)) :
      P (fun i => ((a i).andThenLin (b i)).cost) :=
    (((MerkleBounds.const 500000).mul ha).mul hb).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
  exact chain (drawP.of_le (fun _ => Stage.cost _)) (chain (rtP.of_le (fun _ => Stage.cost _)) (chain spliceP r))
end Foundations.SigmaReplayClosedSplice
