import Definitions.Def_Foundations_SubsetSumJobs
import Definitions.Def_Foundations_SubsetSumDecoderExperiment
import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameCost

/-! Fixed-seed decoder. The public instance is supplied at runtime. Each
translated challenge is passed to the same bit-valued prediction machine.
The final stage lists and checks the candidates on the original instance. -/
namespace Foundations.SubsetSumQueryLoop
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Cslib.BitString Cslib.Crypto.GoldreichLevin Turing
open SubsetSumJobs SubsetSumProjection GenericThresholdSig
variable {n q k : ℕ} [NeZero q]
def fields (v : Instance n q) := v.2 :: List.ofFn v.1
def rows (masks : Fin k → BitString n) := List.ofFn fun j => List.ofFn (masks j)
def queries (masks : Fin k → BitString n) := (listSingles n).flatMap
  (fun x => (nonzeroSelectors k).map fun u => x.zipWith Bool.xor (listXorSelected n u (rows masks)))
def shifts (masks : Fin k → BitString n) (g : ℕ) (z : ZMod q) := (queries masks).map
  (fun r => ((g:ZMod q)*z) :: List.ofFn (shift (SubsetSumDecoderExperiment.bits n r) z))
def cap (w n b : ℕ) := b*(2*(w*(n+1))+1)
noncomputable def collect (M : Machine) (w : ℕ) (masks : Fin k → BitString n) (g : ℕ) (z : ZMod q) :=
  let ds := shifts masks g z
  (SubsetSumJobs.machine w (n+1) ds).andThenLin
    (MapTape.applyAll M (BlameTape.concatM 1 ds.length) (cap w n ds.length) ds.length)

def duplicate (l : ℕ) : Prog 4 := .prim (.copy 2 0) ⨾ NumberKit.frameMoveN 1 2 l ⨾
  .prim (.snoc 1 false) ⨾ NumberKit.moveN 1 0 l
noncomputable def dupM (l : ℕ) := (duplicate l).toMachine 0 1 l

theorem dup_law (v : List Bool) : (dupM v.length).run v=PMF.pure (MultiTapeTM.frame v++v) := by
  have l : (duplicate v.length).LoopFree := ⟨trivial,DHM.lf_frameMoveN ..,trivial,(NextBitHandler.moveFlags ..).1⟩
  have c : (duplicate v.length).CoinFree := by
    simpa [duplicate,CoinFree,coinFreeB] using And.intro (NumberKit.coinFree_frameMoveN (1:Fin 4) 2 v.length)
      (NumberKit.coinFree_moveN (1:Fin 4) 0 v.length)
  rw [dupM,run_toMachine _ (ElGamalM.wf_of_lf _ l) _ _ _ _ le_rfl,law_eq_run_of_coinFree _ c,PMF.pure_map]
  simp only [duplicate,run_seq,run_prim,Prim.apply]
  rw [NumberKit.run_frameMoveN (by decide : (1:Fin 4)≠2) _ _ (by simp [inputStore])]
  simp [NumberKit.run_moveN (by decide : (1:Fin 4)≠0),inputStore,NumberKit.frame_eq,List.append_assoc]

noncomputable def machine (M : Machine) (w : ℕ) (masks : Fin k → BitString n) (g : ℕ) (z : ZMod q) :=
  let l := w*(n+1)
  (dupM l).andThenLin ((Carry.onFirst (collect M w masks g z) (3*l+1)).andThenLin
    (SubsetSumListMachine.machine w n q k))

theorem collect_law (M : Machine) (f : Instance n q → Bool) (w : ℕ) (hw : 2*q≤2^w)
    (hf : ∀ v, M.run (words w (fields v))=PMF.pure [f v]) (masks : Fin k → BitString n)
    (g : ℕ) (z : ZMod q) (v : Instance n q) :
    (collect M w masks g z).run (words w (fields v)) =
      PMF.pure ((queries masks).map fun r => f (challenge (SubsetSumDecoderExperiment.bits n r) g v z)) := by
  let rs := queries masks
  let ds := shifts masks g z
  let ch := fun r => challenge (SubsetSumDecoderExperiment.bits n r) g v z
  let xs := rs.map (fun r => words w (fields (ch r)))
  let ys := rs.map (fun r => [f (ch r)])
  have hz (r : BitString n) : List.zipWith (·+·) (List.ofFn v.1) (List.ofFn (shift r z)) = List.ofFn (v.1+shift r z) := by
    apply List.ext_getElem <;> simp [Pi.add_apply]
  have hj := SubsetSumJobs.law w hw (fields v) ds (by
    intro d hd; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd; simp [fields])
  have ej : (SubsetSumJobs.machine w (n+1) ds).run (words w (fields v)) = PMF.pure (encodeTuple xs) := by
    simpa [xs,ch,rs,ds,shifts,fields,translated,List.map_map,Function.comp_def,challenge,hz] using hj
  have lens (x : Instance n q) : (words w (fields x)).length = w*(n+1) := by
    simp [words,fields,List.length_flatMap,Nat.mul_comm,Nat.mul_add,Function.comp_def,Nat.add_comm]
  have hl : xs.length=ds.length := by simp [xs,ds,rs,shifts]
  have hy : ys.length=xs.length := by simp [ys,xs]
  have ex : xs.map M.run = ys.map PMF.pure := by simp [xs,ys,List.map_map,Function.comp_def,hf]
  have lim := PackTape.tuple_len id xs (w*(n+1)) (by
    intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx; exact (lens _).le)
  rw [collect,Machine.run_andThenLin,ej,PMF.pure_bind,←hl,MapTape.applyAll_run _ _ _ _ (by simpa [cap] using lim),ex,GenericThresholdDec.seq_pure,PMF.pure_bind,←hy,
    BlameTape.concatM_run _ _ (by intro x hx; obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx; simp)]
  simp [ys,rs,ch,←List.flatMap_def,List.flatMap_singleton]
  congr 1
  generalize queries masks = xs
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem law (M : Machine) (f : Instance n q → Bool) (w : ℕ) (hw : 2*q≤2^w)
    (hf : ∀ v, M.run (words w (fields v))=PMF.pure [f v]) (masks : Fin k → BitString n)
    (g : ℕ) (z : ZMod q) (v : Instance n q) :
    (machine M w masks g z).run (words w (fields v)) =
    PMF.pure (List.ofFn (checkCandidates (BitString.SubsetSum.hash v.1) v.2
      (candidateList (fun r => f (challenge r g v z)) masks))) := by
  let P := fun r => f (challenge (SubsetSumDecoderExperiment.bits n r) g v z)
  let input := words w (fields v)
  have hi : input.length=w*(n+1) := by simp [input,words,fields,List.length_flatMap,Nat.mul_comm,Nat.mul_add,Function.comp_def,Nat.add_comm]
  have hb : (queries masks).map P=(SubsetSumBallots.ballots P n k (rows masks)).flatten := by
    simp [queries,SubsetSumBallots.ballots,List.map_flatMap,List.flatMap_map,←List.flatMap_def,List.map_map,Function.comp_def]
  have ein : input = toBits w v.2.val ++ SubsetSumVerifyTape.weights w v.1 := by
    simp [input,fields,words,SubsetSumVerifyTape.weights,List.flatMap_def,List.map_ofFn,Function.comp_def]
  rw [machine,Machine.run_andThenLin,←hi,dup_law,PMF.pure_bind,Machine.run_andThenLin,
    Carry.run_onFirst _ _ input input (by simp [length_frame]; omega),collect_law M f w hw hf,PMF.pure_map,PMF.pure_bind]
  change (SubsetSumListMachine.machine w n q k).run (MultiTapeTM.frame ((queries masks).map P)++input)=_
  rw [hb,ein]
  simpa [P,rows,SubsetSumDecoderExperiment.bits_ofFn] using (SubsetSumListMachine.law hw v.1 v.2 P masks)

def mapBound (t c L b : ℕ) :=
  let K := GGMHM.KM + 6*3^42*65*241
  let R := K*(L+b*(2*t+1)+20*(t+1))^2
  let Q := K*(20*(b+1)*(1+1))^2
  GGMHM.KL*(L+b+R+Q+1)^8*c^6

theorem map_cost (M : Machine) (L b : ℕ) :
    (MapTape.applyAll M (BlameTape.concatM 1 b) L b).cost ≤ mapBound M.time M.cost L b := by
  apply (MLoop.cost_loopMachine_le_pow ..).trans
  apply Nat.mul_le_mul_right
  apply (GGMHM.loopC_le ..).trans
  gcongr
  · exact MapTape.move_cost .. 
  · exact BlameTape.concat_cost ..

def budget (w n k t c : ℕ) (ds : List (List (ZMod q))) :=
  let l := w*(n+1)
  let b := ds.length
  let cc := 500000*SubsetSumJobs.budget w (n+1) ds*mapBound t c (cap w n b) b
  500000*NextBitForward.adapterBudget 4 l (5*l+5)*
    (500000*(Carry.onFirstFactor (3*l+1)*cc)*SubsetSumListMachine.budget w n k)

theorem cost (M : Machine) (w : ℕ) (masks : Fin k → BitString n) (g : ℕ) (z : ZMod q) :
    (machine M w masks g z).cost ≤ budget w n k M.time M.cost (shifts masks g z) := by
  let l := w*(n+1)
  have d : (dupM l).cost ≤ NextBitForward.adapterBudget 4 l (5*l+5) :=
    NextBitForward.adapter_cost (duplicate l) ⟨trivial,DHM.lf_frameMoveN ..,trivial,(NextBitHandler.moveFlags ..).1⟩ _ _ _ _
      (by simp [duplicate,pcount,DHM.pcount_frameMoveN,(NextBitHandler.moveFlags ..).2]; omega)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ d)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul _ (SubsetSumListMachine.cost ..)
  apply Nat.mul_le_mul_left
  apply (Carry.cost_onFirst_le ..).trans
  apply Nat.mul_le_mul_left
  exact (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (SubsetSumJobs.cost ..)) (map_cost ..))

end Foundations.SubsetSumQueryLoop
