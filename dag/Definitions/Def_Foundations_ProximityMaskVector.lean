import Definitions.Def_Foundations_DistinctECBMachine
import Definitions.Def_Foundations_ProximityDerivedMask
import Definitions.Def_Foundations_PRFOutputBlocksReduction

namespace Foundations.ProximityComparison.Vector
open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing GlueP RevocationTree
open PRFOutputBlocks

def bp (Q q : PRG.Params) : BlockCipher.Params := ⟨0,(PRG.paramsWord Q).length,q.outLen⟩
def N (Q q : PRG.Params) := 4*((BlockCipher.paramsWord (bp Q q)).length+(PRG.paramsWord Q).length+q.outLen+2)
def copyLast : Prog 42 := .prim (.copy 41 11)
noncomputable def extract (Q q : PRG.Params) := parseM [9,10,11] copyLast (N Q q) (N Q q)

theorem extract_run (Q q : PRG.Params) (x : List Bool) (hx : x.length = q.outLen) :
    (extract Q q).run (SenderPrep.arg (BlockCipher.paramsWord (bp Q q)) (PRG.paramsWord Q) x) =
      PMF.pure x := by
  rw [extract,SenderPrep.arg,run_parseM _ (by unfold Reserved;decide) _ (by trivial) (by rfl) _ _
    _ rfl (by simp [N,hx];omega) (by simp only [N,encodeTuple_cons,encodeTuple_nil,List.length_append,
      length_frame,List.length_nil,hx];omega)]
  simp [copyLast,run_prim,Prim.apply,ld,updApp]

noncomputable def one (Q q : PRG.Params) (P : ℕ) :=
  (extract Q q).andThenLin ((Single.before q).andThenLin (ModuloChallenge.converter q (P*P)))
theorem one_run (Q q : PRG.Params) (P : ℕ) [Fact P.Prime] (hP : P*P ≤ 2^q.outLen)
    (x : List Bool) (hx : x.length = q.outLen) :
    (one Q q P).run (SenderPrep.arg (BlockCipher.paramsWord (bp Q q)) (PRG.paramsWord Q) x) =
      PMF.pure (ModuloChallenge.reduce q (P*P) x) := by
  rw [one,Machine.run_andThenLin,extract_run _ _ _ hx,PMF.pure_bind,Machine.run_andThenLin,
    Single.before_run _ _ hx.le,PMF.pure_bind,ModuloChallenge.run_converter _ _ hP _ hx]
  rfl

def header (Q q : PRG.Params) (t : ℕ) := MultiTapeTM.frame (Cipher.paramsWord (DistinctECB.Runtime.params 0 (bp Q q) t))
def budget (Q : PRG.Params) := 2*((PRG.paramsWord Q).length+Q.outLen+1)
noncomputable def converter (Q q : PRG.Params) (P t : ℕ) :=
  (Call.addM (header Q q t) (budget Q)).andThenLin (DistinctECB.Runtime.pipeline 0 (bp Q q) t (one Q q P))
noncomputable def bound (Q q : PRG.Params) (P t : ℕ) :=
  500000*Call.addCost (header Q q t).length (budget Q)*DistinctECB.Runtime.costBound 0 (bp Q q) t (one Q q P)
theorem cost (Q q : PRG.Params) (P t : ℕ) : (converter Q q P t).cost ≤ bound Q q P t :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Call.add_cost ..)) (DistinctECB.Runtime.cost ..))

def encode (q : PRG.Params) (P : ℕ) (xs : List (List Bool)) :=
  encodeTuple [(xs.map (ModuloChallenge.reduce q (P*P))).flatten]

theorem run (Q q : PRG.Params) (P : ℕ) [Fact P.Prime] (hP : P*P ≤ 2^q.outLen)
    (xs : List (List Bool)) (hw : ∀ x ∈ xs, x.length = q.outLen)
    (hQ : xs.length*q.outLen ≤ Q.outLen) :
    (converter Q q P xs.length).run (PRG.challengeWord Q xs.flatten) = PMF.pure (encode q P xs) := by
  have hlen := PRFOutputBlocks.Tape.flat_length _ _ (fun x hx => (hw x hx).le)
  rw [converter,Machine.run_andThenLin,Call.add_run _ _ _ (by
    simp only [budget,PRG.challengeWord,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil];omega),
    PMF.pure_bind]
  change (DistinctECB.Runtime.pipeline 0 (bp Q q) xs.length _).run (encodeTuple [Cipher.paramsWord (DistinctECB.Runtime.params 0 (bp Q q) xs.length),PRG.paramsWord Q,xs.flatten]) = _
  rw [DistinctECB.Runtime.pipeline_run 0 (bp Q q) (one Q q P) (PRG.paramsWord Q) rfl xs hw,DistinctECB.Runtime.calls_pure _ _ _ _ (fun x hx => one_run Q q P hP x (hw x hx)),PMF.pure_map]
  rfl

open Probability.PMF SigabaNeo.Lattices.Algo

def digits (q : PRG.Params) (P : ℕ) {t : ℕ} [Fact P.Prime] (z : Fin t → ZMod (P*P)) :=
  encodeTuple [(List.ofFn fun i => ModuloChallenge.residue q (z i)).flatten]

def value {n : ℕ} (P : ℕ) (x : Fin n → Bool) : ZMod (P*P) := (val (PRF.funWord x) : ℕ)

theorem value_law (n P : ℕ) [Fact P.Prime] :
    (uniformOfFintype (Fin n → Bool)).map (value P) = Mask.residue P n := by
  let castZ := fun k : ℕ => (k : ZMod (P*P))
  calc
    _ = ((BitString.uniformList n).map val).map castZ := by
      rw [BitString.uniformList,PMF.map_comp,PMF.map_comp];rfl
    _ = _ := by rw [DHM.map_val_uniformList,PMF.map_comp];rfl

theorem ideal (Q q : PRG.Params) (P t : ℕ) [Fact P.Prime] (hP : P*P ≤ 2^q.outLen)
    (hQ : Q.outLen = t*q.outLen) :
    (PRG.idealInstance Q).bind (converter Q q P t).run =
      (pi fun _ : Fin t => Mask.residue P q.outLen).map (digits q P) := by
  let U := uniformOfFintype (Fin t → Fin q.outLen → Bool)
  have hi : PRG.idealInstance Q = U.map (fun z =>
      PRG.challengeWord Q (List.ofFn fun i => PRF.funWord (z i)).flatten) := by
    unfold PRG.idealInstance uniformWord BitString.uniformList
    rw [hQ,← uniformOfFintype_map_equiv (flattenEquiv t q.outLen)]
    simp only [PMF.map_comp,Function.comp_def]
    congr 1
    funext z
    exact congrArg (PRG.challengeWord Q) (flatten_eq t q.outLen z)
  rw [hi,PMF.bind_map,← value_law,pi_map,pi_uniformOfFintype,PMF.map_comp,← PMF.bind_pure_comp]
  apply bind_congr_on_support
  intro z _
  let xs := List.ofFn fun i => PRF.funWord (z i)
  have hl : xs.length = t := by simp [xs]
  have hr := run Q q P hP xs (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact PRF.funWord_length _)
    (by rw [hl,hQ])
  rw [hl] at hr
  change (converter Q q P t).run (PRG.challengeWord Q xs.flatten) = _
  rw [hr]
  change PMF.pure (encode q P xs) = PMF.pure (digits q P (fun i => value P (z i)))
  simp [encode,digits,value,ModuloChallenge.reduce,ModuloChallenge.residue,xs,List.map_ofFn,
    Function.comp_def,ZMod.val_natCast]

theorem residue_distance (P width t : ℕ) [Fact P.Prime] :
    dist (pi fun _ : Fin t => Mask.residue P width) (uniformOfFintype (Fin t → ZMod (P*P))) ≤
      t*Mask.error P width := by
  rw [← pi_uniformOfFintype]
  apply (dist_pi_le_sum ..).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg t)
  simpa only [Mask.residue,Mask.error,Nat.cast_pow,Nat.cast_ofNat] using
    dist_map_natCast_uniformOfFintype_le (2^width) (P*P)

end Foundations.ProximityComparison.Vector
