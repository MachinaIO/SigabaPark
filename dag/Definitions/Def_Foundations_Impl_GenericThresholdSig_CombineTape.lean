import Definitions.Def_Foundations_Impl_GenericThresholdSig_Jobs

/-! # Threshold signature combiner with explicit blame output -/
namespace Foundations.GenericThresholdSig.CombineTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing ElGamalM GGMHM GlueP
open JobTape (prepM)

def limit (B t : ℕ) := t*(40*B+32)+1

noncomputable def checker (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (B : ℕ) :=
  (prepM b B p.n p.t).andThenLin (BlameTape.machine S (limit B p.t) p.t)

theorem checker_run (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) (B : ℕ)
    (keys : List Word) (m : Word) (J : Finset ℕ) (ws : List Word) (hn : keys.length = p.n)
    (hj : Threshold.IsIndexSet p.n p.t J) (hws : ws.length = p.t) (hb : p.n ≤ B) (hp : (Signature.paramsWord b).length ≤ B)
    (hx : (encodeTuple [ThresholdSig.paramsWord p,encodeTuple keys,m,encFinset J,encodeTuple ws]).length ≤ B) :
    (checker p b S B).run (encodeTuple [ThresholdSig.paramsWord p,encodeTuple keys,m,encFinset J,encodeTuple ws]) =
      PMF.pure (encFinset (bad b S p.n (encodeTuple keys) m J ws)) := by
  rw [checker,Machine.run_andThenLin,JobTape.prep_run _ _ _ _ _ _ _ hn hj hws hb hp hx,PMF.pure_bind,← hj.2]
  apply BlameTape.run_bad _ _ _ _ _ _ _ _ (hj.2.trans hws.symm)
  let ps := (J.sort (· ≤ ·)).zip ws
  have hlen : ps.length = J.card := by simp [ps,List.length_zip,hws,hj.2]
  have hmember (xs : List Word) (w : Word) (hw : w ∈ xs) : w.length ≤ (encodeTuple xs).length := by
    rw [GGM.length_encodeTuple']
    exact (by omega : w.length ≤ 2*w.length+1) |>.trans (List.le_sum_of_mem (List.mem_map_of_mem (f:=fun z : Word => 2*z.length+1) hw))
  have hmax (w : Word) (hw : w ∈ [ThresholdSig.paramsWord p,encodeTuple keys,m,encFinset J,encodeTuple ws]) :=
    (hmember _ w hw).trans hx
  have h := PackTape.tuple_len
    (fun jw : ℕ × Word => BlameTape.job b (Threshold.share p.n (encodeTuple keys) jw.1) m jw.2 (BlameTape.tag jw.1))
    ps (18*B+10) (by
      intro a ha
      have hm := hmax m (by simp)
      have hw := (hmember ws a.2 (List.of_mem_zip ha).2).trans (hmax _ (by simp))
      have ha' : a.1 ∈ J := by simpa using (List.of_mem_zip ha).1
      have hi := Finset.mem_Icc.mp (hj.1 ha')
      have hs : (Threshold.share p.n (encodeTuple keys) a.1).length ≤ B := by
        simp only [Threshold.share,← hn,decodeTuple_encodeTuple,List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : a.1-1 < keys.length),Option.getD_some]
        exact (hmember _ _ (List.getElem_mem ..)).trans (hmax _ (by simp))
      simp [BlameTape.job,BlameTape.tag,GGM.length_encodeTuple',unary]; omega)
  change _ ≤ limit B J.card
  refine h.trans ?_
  rw [hlen,limit]
  exact (Nat.mul_le_mul_left _ (by omega : 2*(18*B+10)+1 ≤ 40*B+32)).trans (by omega)

def preP (B : ℕ) : Prog 42 :=
  .prim (.copy 20 0) ⨾ rdL 20 39 (B+1) [1,2,3,4,5] ⨾ putW 6 [true] ⨾
    frmL 6 B [4,5] ⨾ frmL 41 (4*B+5) [0,6]

theorem pre_shape (B : ℕ) : (preP B).LoopFree ∧ (preP B).CoinFree :=
  ⟨⟨trivial,lf_rdL ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,
   SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_rdL ..)
    (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))))⟩

noncomputable def pre (B : ℕ) := boundedM (preP B) B

theorem pre_run (B : ℕ) (a pk m js ws : Word) (hx : (encodeTuple [a,pk,m,js,ws]).length ≤ B) :
    (pre B).run (encodeTuple [a,pk,m,js,ws]) = PMF.pure (MultiTapeTM.frame (encodeTuple [a,pk,m,js,ws]) ++ encodeTuple [true :: encodeTuple [js,ws]]) := by
  let xs := [a,pk,m,js,ws]
  let x := encodeTuple xs
  have h := hx
  simp [GGM.length_encodeTuple'] at h
  rw [pre,run_boundedM _ (pre_shape ..).1 (pre_shape ..).2,List.take_of_length_le (by omega)]
  simp only [preP,run_seq,run_prim,Prim.apply]
  rw [run_rdL (by decide : (20:Fin 42) ≠ 39) (B+1) [1,2,3,4,5] xs [] _ rfl (by decide) (by decide)
    (by intro z hz; simp [xs] at hz; rcases hz with rfl|rfl|rfl|rfl|rfl <;> omega)
    (by simp [xs,inputStore]) (by simp [inputStore]),run_putW]
  rw [run_frmL_full 6 B [4,5] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [xs,updApp,inputStore] <;> omega)]
  rw [run_frmL 41 _ [0,6] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl | rfl <;> simp [xs,updApp,inputStore,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [xs,updApp,inputStore,clrL,encodeTuple_cons,encodeTuple_nil]

def postP (L : ℕ) : Prog 42 := rdN 1 0 39 (L+1) ⨾
  .ifBlank 1 (.prim (.copy 41 0)) (putW 2 [false] ⨾ mvL 2 1 L ⨾ frmN 41 2 (L+1))

theorem post_shape (L : ℕ) : (postP L).LoopFree ∧ (postP L).CoinFree := by
  have a := cf_rdN (1:Fin 42) 0 39 (L+1)
  have b := coinFree_putW (2:Fin 42) [false]
  have c := cf_mvL (2:Fin 42) 1 L
  have d := cf_frmN (41:Fin 42) 2 (L+1)
  constructor
  · exact ⟨lf_rdN ..,trivial,loopFree_putW ..,lf_mvL ..,lf_frmN ..⟩
  · simp only [Prog.CoinFree] at *
    simp [postP,Prog.coinFreeB, *]

noncomputable def post (L N : ℕ) := boundedM (postP L) N
theorem post_run (L N : ℕ) (bad sig : Word) (hb : bad.length ≤ L)
    (hx : (MultiTapeTM.frame bad ++ encodeTuple [sig]).length ≤ N) :
    (post L N).run (MultiTapeTM.frame bad ++ encodeTuple [sig]) =
      PMF.pure (encodeTuple [if bad = [] then sig else false::bad]) := by
  rw [post,run_boundedM _ (post_shape ..).1 (post_shape ..).2,List.take_of_length_le (by omega)]
  rw [postP,run_seq,run_rdN (by decide) (by decide) (by decide) bad (encodeTuple [sig]) _ _
    (by simp [inputStore]) (by simp [inputStore]) (by omega),run_ifBlank]
  by_cases h : bad = []
  · simp [h,inputStore,run_prim,Prim.apply]
  · simp [h,inputStore,run_seq,run_putW,run_mvL (by decide : (2:Fin 42) ≠ 1),List.take_of_length_le hb,encodeTuple_single]
    rw [run_frmN (by decide) _ _ (by simp; omega)]
    simp

end Foundations.GenericThresholdSig.CombineTape
