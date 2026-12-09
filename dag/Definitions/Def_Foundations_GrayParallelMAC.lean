import Definitions.Def_Foundations_CMACGeneralReduction
import Definitions.Def_Foundations_CMACOneBlockSecurity

/-! # Optimized single-key PMAC (Boneh–Shoup §6.11, p. 245)
Black and Rogaway, *A Block-Cipher Mode of Operation for Parallelizable
Message Authentication*, fig. 1. The supplied additive field representation
uses the standard polynomial-basis bit ordering (constant coefficient last).
The mask for maskedBlocks position i uses the reflected Gray code at i+1.
The caller restricts raw length to n·2ⁿ as in the specification.
-/
namespace Foundations.GrayParallelMAC
open SigabaNeo Cslib EncodedPRF PrefixCBCExpansion
abbrev W := List Bool
def gray (n i : ℕ) : Block n := fun b => (i ^^^ (i/2)).testBit (n-1-b.val)
def scale {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (c : K) (s : Block n) :=
  e.symm (e s*c)
def maskedBlocks {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (s : Block n) (i : ℕ) :
    List (Block n) → List (Block n)
  | [] => []
  | b::bs => (b+scale e (e (gray n i)) s)::maskedBlocks e s (i+1) bs
theorem length_prefix {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (s : Block n)
    (i : ℕ) (bs : List (Block n)) : (maskedBlocks e s i bs).length=bs.length := by
  induction bs generalizing i <;> simp [maskedBlocks, *]
def ending {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (s : Block n)
    (q : StandardMACPadding.Parts n) (hn : 0<n) :=
  let z := StandardMACPadding.classes hn q
  if z.1 then z.2.2 + scale e X⁻¹ s else z.2.2
def tag {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hn : 0<n)
    (g : Block n → Block n) (q : W) :=
  let s := g 0
  let p := CMACRawParts.readParts n hn q
  g (ending e X s p hn + ((maskedBlocks e s 1 p.1).map g).sum)
def body {n T w : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hn : 0<n)
    (hw : w≤n) (s : Block n) : Tree (Relay.WordLe T) (Block w) → Tree (Block n) (Block n)
  | .pure b => .pure b
  | .liftBind q k =>
    let p := CMACRawParts.readParts n hn q.val
    HashIndexedXor.scan (fun z => .liftBind z fun y => body e X hn hw s (k (TruncatedCBC.first hw y)))
      (maskedBlocks e s 1 p.1) (ending e X s p hn)
def test {n T w : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hn : 0<n)
    (hw : w≤n) (a : Tree (Relay.WordLe T) (Block w)) : Tree (Block n) (Block n) :=
  .liftBind 0 fun s => body e X hn hw s a
theorem correct {n T w : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hn : 0<n)
    (hw : w≤n) (a : Tree (Relay.WordLe T) (Block w)) (g : Block n → Block n) :
    let t := transcript g (test e X hn hw a)
    let u := transcript (fun q => TruncatedCBC.first hw (tag e X hn g q.val)) a
    t.1=u.1 ∧ t.2.length≤1+(T/n+1)*u.2.length := by
  let f := fun q : Relay.WordLe T => TruncatedCBC.first hw (tag e X hn g q.val)
  have go (a : Tree (Relay.WordLe T) (Block w)) :
      (transcript g (body e X hn hw (g 0) a)).1=(transcript f a).1 ∧
      (transcript g (body e X hn hw (g 0) a)).2.length≤(T/n+1)*(transcript f a).2.length := by
    induction a with
    | pure b => exact ⟨rfl,by change 0≤_*0;simp⟩
    | liftBind q k ih =>
      let p := CMACRawParts.readParts n hn q.val
      have sz : p.1.length≤T/n := (Nat.le_div_iff_mul_le hn).mpr ((CMACGeneralReduction.prefix_size hn q.val).trans q.property)
      have h := ih (f q)
      rw [body,HashIndexedXor.scan_law]
      refine ⟨h.1,?_⟩
      change (_ ++ _ :: (transcript g (body e X hn hw (g 0) (k (f q)))).2).length≤
        (T/n+1)*((transcript f (k (f q))).2.length+1)
      simp only [List.length_append,List.length_cons,length_prefix,Nat.mul_add,Nat.mul_one]
      change p.1.length+_≤_;omega
  have h := go a
  refine ⟨h.1,?_⟩
  change (transcript g (body e X hn hw (g 0) a)).2.length+1≤1+_
  simpa [f,Nat.add_comm] using Nat.succ_le_succ h.2

def finalPerm {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hX : X≠0) : Block n ≃ Block n :=
  e.toEquiv.trans ((Equiv.mulRight₀ X⁻¹ (inv_ne_zero hX)).trans e.symm.toEquiv)

theorem full_tag {n : ℕ} {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hX : X≠0)
    (hn : 0<n) (g : Block n → Block n) (x : Block n) :
    tag e X hn g (PRF.funWord x)=CMACOneBlockSecurity.tag (finalPerm e X hX) g x := by
  simp [tag,CMACRawParts.readParts,PRF.funWord_length,PRF.wordFun_funWord,ending,
    StandardMACPadding.classes,maskedBlocks,CMACOneBlockSecurity.tag,finalPerm,scale]

theorem one_block (n Q : ℕ) {K : Type} [Field K] (e : Block n ≃+ K) (X : K) (hX : X≠0) (hn : 0<n) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (limit : ∀ f,(transcript f a).2.length ≤ Q) :
    let d := finalPerm e X hX
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
    (∀ g,(transcript g (CMACOneBlockSecurity.test d a)).2.length ≤ Q+1) ∧
      |win (F.map (fun g x => GrayParallelMAC.tag e X hn g (PRF.funWord x))) a - win U a| ≤
        |win F (CMACOneBlockSecurity.test d a) - win U (CMACOneBlockSecurity.test d a)| + (Q:ℝ)/2^n := by
  let d := finalPerm e X hX
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
  have eq (H : PMF (Block n → Block n)) : win (H.map (CMACOneBlockSecurity.tag d)) a=win H (CMACOneBlockSecurity.test d a) := by
    simp only [win,PMF.map_comp,Function.comp_def,(CMACOneBlockSecurity.trace d a _).1]
  have point := CMACSeedPoint.point d a Q limit
  dsimp only at point
  have gap : |win (U.map (CMACOneBlockSecurity.tag d)) a-win U a| ≤ (Q:ℝ)/2^n := by
    unfold win
    rw [CMACOneBlockSecurity.distribution,PMF.map_bind]
    simpa only [PMF.map_comp,Function.comp_def,U] using point
  simp only [full_tag e X hX hn]
  change (∀ g,(transcript g (CMACOneBlockSecurity.test d a)).2.length ≤ Q+1) ∧ |win (F.map (CMACOneBlockSecurity.tag d)) a-win U a| ≤ _
  refine ⟨fun g => (CMACOneBlockSecurity.trace d a g).2.le.trans (Nat.succ_le_succ (limit _)),?_⟩
  rw [eq F]
  rw [eq U] at gap
  exact (abs_sub_le _ _ _).trans (add_le_add_right gap _)

end Foundations.GrayParallelMAC
