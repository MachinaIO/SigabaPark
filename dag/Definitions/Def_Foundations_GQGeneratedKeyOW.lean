import Definitions.Def_Foundations_GQIDImpl
/-! # One-wayness of the compiled RSA-root key generator
Boneh–Shoup, Example 19.5. A machine given the generated public key must
return any valid encoded witness. The same machine inverts an ordinary uniform
RSA challenge, up to the bounded sampling error of the honest generator. -/
namespace Foundations.GQGeneratedKeyOW
open SigabaNeo Cslib GQTape GQIDImpl NumberKit
open scoped ENNReal
open Classical in
noncomputable def good (w n e : ℕ) (vk raw : List Bool) :=
  decide (∃ u : U n, vk=word w (u^e) ∧ raw=word w u)
noncomputable def generated (p : ID.Params) (I : Impl ID.sig) (w n e : ℕ) (A : Machine) :=
  (ID.gen p I).bind (fun k => (A.run k.1).map (good w n e k.1))
noncomputable def invert (w n e : ℕ) (A : Machine) (y : U n) :=
  (A.run (word w y)).map (GQThreeChannel.root w e y)
theorem bound (p : ID.Params) (k h l r e s : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r)) (he : e<2^(k+1))
    (cop : (Nat.card (U (l*r))).Coprime e) (A : Machine) :
    generated p (impl p k h (l*r) e s) (k+1) (l*r) e A true ≤
      (Probability.PMF.uniformOfFintype (U (l*r))).bind (invert (k+1) (l*r) e A) true+
        ENNReal.ofReal ((1/2:ℝ)^s) := by
  have hn : 1<l*r := by nlinarith [hl.two_le,hr.two_le]
  have predicate (y : U (l*r)) : good (k+1) (l*r) e (word (k+1) y)=GQThreeChannel.root (k+1) e y := by
    funext raw;unfold good GQThreeChannel.root;congr 1
    apply propext
    constructor
    · rintro ⟨u,hy,hh⟩;exact ⟨u,((word_inj _ _ hw) hy).symm,hh⟩
    · rintro ⟨u,hy,hh⟩;exact ⟨u,congrArg _ hy.symm,hh⟩
  let F := invert (k+1) (l*r) e A
  have error := tsum_mul_le_of_dominated (GQSample.sampling_error l r (k+1) s hl hr apart hw tight)
    (fun u : U (l*r) => F (u^e) true) (fun u => PMF.coe_le_one _ _)
  simp only [ENNReal.ofReal_one,one_mul,←PMF.bind_apply] at error
  have perm := congrArg (fun D : PMF (U (l*r)) => D.bind F) (PreimageSigma.gq_public_key (l*r) e cop)
  rw [PMF.bind_map] at perm
  rw [generated,gen p k h (l*r) e s hn hw he,PMF.bind_map]
  simp only [Function.comp_def,GQThreeChannel.key,predicate]
  change ((GQSample.coins (k+1) s (l*r)).bind (fun u => F (u^e))) true≤_
  rw [←perm]
  exact error
end Foundations.GQGeneratedKeyOW
