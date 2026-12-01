import Definitions.Def_Foundations_CMACMultiblock

/-! Bit-string evaluation and single-key PRF advantage for arbitrarily many full blocks. -/
set_option maxHeartbeats 1200000
namespace Foundations.CMACMultiblockWire
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
open CMACMultiblock (Msg blocks tag)
def word {n L : ℕ} (q : Msg n L) := ((List.ofFn q.val).map PRF.funWord).flatten

theorem parts {n : ℕ} (hn : 0<n) (xs : List (Block n)) (v : Block n) :
    CMACRawParts.readParts n hn ((xs.map PRF.funWord).flatten++PRF.funWord v)=(xs,Sum.inl v) := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.flatten_nil,List.nil_append]
    rw [CMACRawParts.readParts]
    simp [PRF.funWord_length,PRF.wordFun_funWord]
  | cons x xs ih =>
    simp only [List.map_cons,List.flatten_cons,List.append_assoc]
    rw [CMACRawParts.readParts,dif_pos (by simp [PRF.funWord_length];omega)]
    simp only [List.take_left' (PRF.funWord_length x),List.drop_left' (PRF.funWord_length x),PRF.wordFun_funWord,ih]

theorem implemented {n L : ℕ} (hn : 0<n) (r : W) (g : Block n → Block n) (q : Msg n L) :
    CMACCallerCorrect.tag n hn (r++[true]) (CBCFixedInputs.raw g) (word q) n=PRF.funWord (tag r g q) := by
  let head := List.ofFn fun i : Fin (L+1) => q.val i.castSucc
  let v := q.val (Fin.last (L+1))
  have wire : word q=(head.map PRF.funWord).flatten++PRF.funWord v := by
    rw [word,List.ofFn_succ_last];simp [head,v]
  have bl (s : Block n) : List.ofFn (blocks s q)=head++[v+s] := by
    rw [List.ofFn_succ_last]
    simp [blocks,head,v,Fin.castSucc_ne_last]
  rw [CMACGeneralReduction.implemented,wire,tag,bl]
  simp [CMACGeneralReduction.rawTag,CMACGeneralReduction.data,parts hn,StandardMACPadding.classes,
    DualFinalMask.enc,DualFinalMask.key,MaskedLastPrefix.encode,CMACDoubling.keys,CMACMaskPermutation.mask,
    List.take_of_length_le (PRF.funWord_length _).le]

def test {n L : ℕ} (r : W) (a : Tree (Msg n L) (Block n)) : Tree (Block n) (Block n) :=
  .liftBind 0 fun s => expand (forward (CMACMultiblock.encode (CMACMaskPermutation.mask r s)) a)

theorem trace {n L : ℕ} (r : W) (a : Tree (Msg n L) (Block n)) (g : Block n → Block n) :
    (transcript g (test r a)).1=(transcript (tag r g) a).1 ∧
      (transcript g (test r a)).2.length≤1+(L+2)*(transcript (tag r g) a).2.length := by
  let b := forward (CMACMultiblock.encode (CMACMaskPermutation.mask r (g 0))) a
  have h := PrefixCBCExpansion.run g b
  change (transcript g (expand b)).1=(transcript (cbcMacFinite g) b).1 ∧
    (transcript g (expand b)).2.length≤(L+2)*(transcript (cbcMacFinite g) b).2.length at h
  have eq := forward_trace (CMACMultiblock.encode (CMACMaskPermutation.mask r (g 0))) (cbcMacFinite g) a
  rw [show transcript (cbcMacFinite g) b=_ from eq] at h
  have he : cbcMacFinite g ∘ CMACMultiblock.encode (CMACMaskPermutation.mask r (g 0)) = (tag r g : Msg n L → Block n) := rfl
  rw [he] at h
  change (transcript g (expand b)).1=_ ∧ (transcript g (expand b)).2.length+1≤_
  refine ⟨h.1,?_⟩
  simp only [List.length_map] at h
  omega

attribute [local irreducible] CMACCallerCorrect.tag tag prob transcript

theorem bound {n L : ℕ} (hn : 0<n) (r : W) (a : Tree (Msg n L) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) (F : PMF (Block n → Block n)) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let R := Probability.PMF.uniformOfFintype (Msg n L → Block n)
    let win := fun (D : PMF (Block n → Block n)) => prob (D.map fun g => (transcript g (test r a)).1) (·=true)
    (∀ g,(transcript g (test r a)).2.length≤1+(L+2)*Q) ∧
    |prob (F.map (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn (r++[true]) (CBCFixedInputs.raw g) (word q) n)) a).1)) (·=true)-
      prob (R.map (fun h => (transcript h a).1)) (·=true)|≤
      |win F-win U|+((Q+1:ℕ):ℝ)^2*((L+2:ℕ):ℝ)^2/(2*2^n) := by
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let R := Probability.PMF.uniformOfFintype (Msg n L → Block n)
  let w := fun (D : PMF (Block n → Block n)) => prob (D.map fun g => (transcript (tag r g) a).1) (·=true)
  let ideal := prob (R.map fun f => (transcript f a).1) (·=true)
  constructor
  · intro g;exact (trace r a g).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (limit _)) 1)
  · have verdict (g : Block n → Block n) : (transcript g (test r a)).1=(transcript (tag r g) a).1 := (trace r a g).1
    simp only [implemented,PRF.wordFun_funWord,verdict]
    change |w F-ideal|≤|w F-w U|+_
    exact (abs_sub_le (w F) (w U) ideal).trans (add_le_add le_rfl (CMACMultiblock.smooth r a Q limit))
end Foundations.CMACMultiblockWire
