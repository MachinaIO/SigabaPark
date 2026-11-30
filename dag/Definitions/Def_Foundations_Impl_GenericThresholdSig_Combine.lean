import Definitions.Def_Foundations_Impl_GenericThresholdSig_CombineTape

/-! # Correctness and cost of the generic threshold signature combiner -/
namespace Foundations.GenericThresholdSig.CombineTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP MerkleBounds

def scale (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :=
  p.n + (ThresholdSig.paramsWord p).length + (Signature.paramsWord b).length + Signature.cost S + 1

def cap (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) := 100*(scale p b S)^2

noncomputable def machine (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :=
  let B := cap p b S
  let C := checker p b S B
  let N := 10*B+15
  (pre B).andThenLin ((Carry.onFirst C N).andThenLin (post C.time (2*C.time+1+N)))

theorem input_len (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (ks : List Key)
    (m : Word) (J : Finset ℕ) (ws : List Word) (hk : ks.length = p.n)
    (hall : ∀ k ∈ ks, k ∈ (Signature.keyGen b S).support) (hm : ThresholdSig.IsMsg p m)
    (hj : Threshold.IsIndexSet p.n p.t J) (hws : ws.length = p.t) (hw : ∀ w ∈ ws, w.length ≤ Signature.cost S) :
    (encodeTuple [ThresholdSig.paramsWord p, (pack ks).1, m, encFinset J, encodeTuple ws]).length ≤ cap p b S := by
  let Z := scale p b S
  have hn : p.n ≤ Z := by dsimp [Z,scale]; omega
  have ht : p.t ≤ Z := p.t_le.trans hn
  have h0 : 1 ≤ Z := by dsimp [Z,scale]; omega
  have hc : Signature.cost S ≤ Z := by dsimp [Z,scale]; omega
  have hp : (ThresholdSig.paramsWord p).length ≤ Z := by dsimp [Z,scale]; omega
  have hm' := ElGamalM.le_length_encFinset hm
  have hmsg : m.length ≤ Z := by simp [ThresholdSig.paramsWord,GGM.length_encodeTuple'] at hp; omega
  have ha : ((pack ks).1).length ≤ Z*(2*Z+1) := by
    apply (PackTape.tuple_len Prod.fst ks Z ?_).trans (Nat.mul_le_mul_right _ (hk ▸ hn))
    intro k h
    have h' := (HashSignM.len_keys_le b S (hall k h)).1
    unfold Signature.cost at hc; omega
  have hb : (encFinset J).length ≤ Z*(2*Z+1) := by
    apply (PackTape.tuple_len unary (J.sort (· ≤ ·)) Z ?_).trans (Nat.mul_le_mul_right _ (by simpa [hj.2] using ht))
    intro i hi
    have hj' := (Finset.mem_Icc.mp (hj.1 (show i ∈ J by simpa using hi))).2
    simpa [unary] using hj'.trans hn
  have hs : (encodeTuple ws).length ≤ Z*(2*Z+1) := by
    have h := PackTape.tuple_len id ws Z (fun w h => (hw w h).trans hc)
    simpa using h.trans (Nat.mul_le_mul_right _ (hws ▸ ht))
  change _ ≤ 100*Z^2
  rw [GGM.length_encodeTuple']
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  nlinarith [Nat.mul_le_mul h0 h0]

open Classical in
theorem machine_run (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (ks : List Key)
    (m : Word) (J : Finset ℕ) (ws : List Word) (hk : ks.length = p.n)
    (hall : ∀ k ∈ ks, k ∈ (Signature.keyGen b S).support) (hm : ThresholdSig.IsMsg p m)
    (hj : Threshold.IsIndexSet p.n p.t J) (hws : ws.length = p.t) (hw : ∀ w ∈ ws, w.length ≤ Signature.cost S) :
    (machine p b S).run (encodeTuple [ThresholdSig.paramsWord p,(pack ks).1,m,encFinset J,encodeTuple ws]) =
      PMF.pure (encodeTuple [if bad b S p.n (pack ks).1 m J ws = ∅ then true :: signature J ws
        else false :: encFinset (bad b S p.n (pack ks).1 m J ws)]) := by
  let B := cap p b S
  let C := checker p b S B
  let x := encodeTuple [ThresholdSig.paramsWord p,(pack ks).1,m,encFinset J,encodeTuple ws]
  let yes := true :: signature J ws
  let F := bad b S p.n (pack ks).1 m J ws
  have hx := input_len p b S ks m J ws hk hall hm hj hws hw
  change x.length ≤ B at hx
  have hz : scale p b S ≤ B := by
    dsimp [B,cap]
    have : 1 ≤ scale p b S := by unfold scale; omega
    nlinarith
  have hB : p.n ≤ B := by unfold scale at hz; omega
  have hb : (Signature.paramsWord b).length ≤ B := by unfold scale at hz; omega
  have hlen : (MultiTapeTM.frame x ++ encodeTuple [yes]).length ≤ 10*B+15 := by
    dsimp [x] at hx
    simp [GGM.length_encodeTuple'] at hx
    simp [x,yes,signature,GGM.length_encodeTuple']; omega
  have hc : C.run x = PMF.pure (encFinset F) :=
    checker_run p b S B (ks.map Prod.fst) m J ws (by simpa using hk) hj hws hB hb hx
  have hf := MLoop.length_le_time_of_mem_run C x (encFinset F) (by simp [hc])
  have hpre : (pre B).run x = PMF.pure (MultiTapeTM.frame x ++ encodeTuple [yes]) :=
    pre_run B _ _ _ _ _ hx
  change (((pre B).andThenLin ((Carry.onFirst C (10*B+15)).andThenLin _)).run x) = _
  rw [Machine.run_andThenLin,hpre,PMF.pure_bind,Machine.run_andThenLin,
    Carry.run_onFirst _ _ _ _ hlen,hc,PMF.pure_map,PMF.pure_bind,post_run C.time (2*C.time+1+(10*B+15)) _ _ hf (by
      simp only [List.length_append,MultiTapeTM.length_frame] at hlen ⊢; omega)]
  have iff0 : encFinset F = [] ↔ F = ∅ := by
    change encodeTuple _ = [] ↔ _
    constructor
    · intro he
      have h := encodeTuple_injective (he.trans encodeTuple_nil.symm)
      have hl := congrArg List.length h
      simpa using hl
    · intro he; rw [he]; simp [encodeTuple_nil]
  simp [iff0,yes,F]

end Foundations.GenericThresholdSig.CombineTape
