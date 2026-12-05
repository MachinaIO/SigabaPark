import Definitions.Def_Foundations_BLSBoundedReduction
import Definitions.Def_Foundations_BLSVerifyMachine

/-! # A single closed machine draws a private BLS table entry -/
namespace Foundations.BLSEntryMachine
open SigabaNeo.Tape.Prog SigabaNeo SigabaNeo.Lattices.Algo Cslib ROM Pairing BLSGroupROM
open ShamirRoot RSAHashWires RSAHashStages GQTape MerkleBounds BLSBoundedSampler

def widthOf (n : ℕ) := n.log2+1
def boxed (n : ℕ) := 2*widthOf n+1
noncomputable def draw (n t : ℕ) : Stage := BLSVerifyMachine.evaluator (machine (widthOf n) t)
def arg (n : ℕ) : Expr := .literal (input (widthOf n) n)
def zeroTest (n : ℕ) : Expr := tuple [.reg 0,.literal (BLSBoundedSampler.word (widthOf n) 0)]

noncomputable def marking (n t : ℕ) : Stage :=
  seq (save [] (arg n) (draw n t))
    (seq (route [boxed n] (zeroTest n)) (compareWords (boxed n)))

def encode (P : Certified.Params) (e : Entry P) :=
  encodeTuple [[e.1],toBits (widthOf P.val.q) e.2.val]

noncomputable def sampler (n q t : ℕ) : Stage :=
  seq (marking n t) (seq (save [1] (arg q) (draw q t))
    (route [boxed q,1] (.cat (.framed (.reg 1)) (.reg 0))))

theorem word_len (n j : ℕ) : (BLSBoundedSampler.word (widthOf n) j).length = boxed n := by
  simp [BLSBoundedSampler.word,boxed,encodeTuple_cons,encodeTuple_nil,Tape.Prog.length_frame]

theorem word_zero (n : ℕ) [NeZero n] (i : Fin n) :
    BLSBoundedSampler.word (widthOf n) i.val = BLSBoundedSampler.word (widthOf n) 0 ↔ i=0 := by
  constructor
  · intro h
    have e := encodeTuple_injective h
    simp only [List.cons.injEq,and_true] at e
    have v := congrArg val e
    unfold widthOf at v
    rw [ModArith.toBits_lt_val (i.isLt.trans Nat.lt_log2_self),ModArith.toBits_lt_val (by positivity)] at v
    exact Fin.ext (by simpa using v)
  · rintro rfl; simp

theorem save_draw (n t : ℕ) [NeZero n] (ks : List ℕ) (ws : List Word) (hl : ws.map List.length=ks) :
    (save ks (arg n) (draw n t)).M.run (encodeTuple ws) =
      (boundedFin n t).map (fun i => encodeTuple (BLSBoundedSampler.word (widthOf n) i.val::ws)) := by
  rw [save_law _ _ _ _ hl]
  simp only [arg,eval,List.map_id_fun,List.map_id] 
  change ((machine (n.log2+1) t).run (input (n.log2+1) n)).map _ = _
  rw [machine_fin,PMF.map_comp]
  rfl

theorem mark_finish (n : ℕ) [NeZero n] (i : Fin n) :
    (seq (route [boxed n] (zeroTest n)) (compareWords (boxed n))).M.run
      (encodeTuple [BLSBoundedSampler.word (widthOf n) i.val]) = PMF.pure (encodeTuple [[decide (i=0)]]) := by
  let x := BLSBoundedSampler.word (widthOf n) i.val
  let z := BLSBoundedSampler.word (widthOf n) 0
  have a : (route [boxed n] (zeroTest n)).M.run (encodeTuple [x]) =
      PMF.pure (encodeTuple [x,z]) := by
    simpa [zeroTest,tuple,eval,RSAHashWires.frame_id,z,encodeTuple_cons,encodeTuple_nil] using
      route_run [boxed n] (zeroTest n) [x] (by simp [x,word_len])
  rw [followed _ _ _ _ a,compare_run _ _ _ (word_len n i.val).le (word_len n 0).le]
  simp only [x,z,word_zero]

theorem mark_law (n t : ℕ) [NeZero n] :
    (marking n t).M.run [] = (boundedFin n t).map (fun i => encodeTuple [[decide (i=0)]]) := by
  rw [marking,ShamirRoot.seq,Machine.run_andThenLin]
  have h := save_draw n t [] [] rfl
  rw [encodeTuple_nil] at h
  rw [h,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  exact fun i _ => mark_finish n i

theorem finish (P : Certified.Params) (t : ℕ) (b : Bool) :
    (seq (save [1] (arg P.val.q) (draw P.val.q t))
      (route [boxed P.val.q,1] (.cat (.framed (.reg 1)) (.reg 0)))).M.run (encodeTuple [[b]]) =
      (boundedFin P.val.q t).map (fun j => encode P (b,j)) := by
  rw [ShamirRoot.seq,Machine.run_andThenLin,save_draw P.val.q t [1] [[b]] rfl,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro j _
  simpa [eval,Function.comp_def,encode,RSAHashWires.frame_id,BLSBoundedSampler.word,encodeTuple_cons,encodeTuple_nil] using
    route_run [boxed P.val.q,1] (.cat (.framed (.reg 1)) (.reg 0)) [BLSBoundedSampler.word (widthOf P.val.q) j.val,[b]] (by simp [word_len])

theorem law (P : Certified.Params) (Q t : ℕ) :
    (sampler (Q+1) P.val.q t).M.run [] = (BLSBoundedReduction.entries P Q t).map (encode P) := by
  rw [sampler,ShamirRoot.seq,Machine.run_andThenLin,mark_law,PMF.bind_map,
    BLSBoundedReduction.entries,PMF.map_bind,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro i _
  simpa only [Function.comp_def,PMF.map_comp,BLSBoundedReduction.mark] using finish P t (decide (i=0))

section Cost
variable {ι : Type} {size : ι → ℕ} (f g h : ι → ℕ)
theorem draw_cost (hf : Poly size (fun i => widthOf (f i))) (ht : Poly size h) :
    Poly size (fun i => (draw (f i) (h i)).bound) := by
  obtain ⟨K,d,hK⟩ := uniform_cost
  apply ((MerkleBounds.const K).mul (((hf.add ht).add (MerkleBounds.const 1)).pow d)).of_le
  exact fun i => hK _ _

theorem stages (hf : Poly size (fun i => widthOf (f i))) (hg : Poly size (fun i => widthOf (g i)))
    (ht : Poly size h) : Poly size (fun i => (sampler (f i) (g i) (h i)).bound) := by
  unfold sampler marking
  apply GQCost.sqStage (GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ (draw_cost f h hf ht))
    (GQCost.sqStage (GQCost.rt _ _ ?_ ?_) (GQCost.cmp_bound ?_)))
    (GQCost.sqStage (GQCost.sv _ _ _ ?_ ?_ (draw_cost g h hg ht)) (GQCost.rt _ _ ?_ ?_))
  all_goals simp only [bytes,width,zeroTest,tuple,arg,word_len,boxed,input,enc_len,
    List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,length_toBits]
  all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
end Cost

end Foundations.BLSEntryMachine
