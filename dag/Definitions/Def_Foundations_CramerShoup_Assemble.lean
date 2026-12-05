import Definitions.Def_Foundations_CramerShoup_Encrypt
import Definitions.Def_Foundations_CramerShoup_Clip

/-! # Assembly of the three Cramer–Shoup machines -/
namespace Foundations.CSM

open SigabaNeo Foundations

private noncomputable def implementation (D : CramerShoup.Comp → Machine) (hD : ∀ C, (D C).Deterministic) (C : CramerShoup.Comp) (t : ℕ) : Impl PKE.sig where
  machine a := if a = PKE.Alg.keyGen then keyGenM C t else if a = PKE.Alg.enc then encryptM C t else D C
  deterministic a h := by
    by_cases hg : a = PKE.Alg.keyGen
    · subst a; exact absurd h (by decide)
    by_cases he : a = PKE.Alg.enc
    · subst a; exact absurd h (by decide)
    simpa only [hg,he,if_false] using hD C

private theorem output_law (D : PMF (List Bool)) :
    ((D.map (fun w => encodeTuple [w])).map (fun w => (decodeTuple 1 w).getD 0 [])) = D := by
  rw [PMF.map_comp]
  have he : (fun w => (decodeTuple 1 w).getD 0 []) ∘ (fun w => encodeTuple [w]) = id := by
    funext w
    change (decodeTuple [w].length (encodeTuple [w])).getD 0 [] = w
    rw [decodeTuple_encodeTuple]; rfl
  rw [he,PMF.map_id]

theorem assemble (D : CramerShoup.Comp → Machine) (hD : ∀ C, (D C).Deterministic)
    (hB : Bounded (fun C _ => D C))
    (hRun : ∀ C : CramerShoup.Comp, C.P.Valid → ∀ t r,
      r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support → ∀ ct,
      (D C).run (decInput C r ct) = (CramerShoup.csDec C r ct).map (fun w => encodeTuple [w])) :
    ∃ K d : ℕ, ∀ (C : CramerShoup.Comp) (t : ℕ), C.P.Valid →
      ∃ (impl : Impl PKE.sig) (st : ℕ → CramerShoup.Rest → List Bool),
        CramerShoup.Laws C impl (NumberKit.expSampler C.P.q t) st ∧
        PKE.cost impl ≤ K * (C.P.width + t + C.p.secBits + (encFinset C.p.msgLens).length + C.pH.keyLen +
          C.pH.digestLen + (TCRHash.paramsWord C.pH).length + (KDF.paramsWord C.pK).length +
          (Cipher.paramsWord C.pC).length + C.ctLen + TCRHash.cost C.hH + KDF.cost C.h +
          AE.cost C.e + 1) ^ d := by
  obtain ⟨ke,de,he⟩ := CSM.bounded_encrypt
  obtain ⟨kd,dd,hd⟩ := hB
  let kg := 500000^12 * CSM.KMX^13
  let d := 52 + de + dd
  refine ⟨kg+ke+kd,d,fun C t hv => ⟨implementation D hD C t,fun _ => CSM.st C,?_,?_⟩⟩
  · constructor
    · exact CSM.keyGen_law C hv t _ rfl
    · intro a _ r hr m hm
      simp only [PKE.enc,out1,Impl.run]
      change (((CSM.encryptM C t).run (encodeTuple [pwE C,CramerShoup.pkWord C a r,m])).map _).map _ = _
      rw [PMF.map_comp,CSM.run_encryptM C hv t a r m (CSM.rest_bounds C hv t hr).1 hm]
      exact output_law _
    · intro a _ r hr ct
      simp only [PKE.dec,out1,Impl.run]
      change (((D C).run (CSM.decInput C r ct)).map _).map _ = _
      rw [PMF.map_comp,hRun C hv t r hr ct]
      exact output_law _
  · have powMono (k i : ℕ) (hi : i ≤ d) :
        k * CSM.X C t ^ i ≤ k * CSM.X C t ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (CSM.one_le_X C t) hi)
    have hg := (CSM.cost_keyGenM C t).trans (powMono kg 52 (by unfold d; omega))
    have hE := (he C t).trans (powMono ke de (by unfold d; omega))
    have hDec :=  (hd C t).trans (powMono kd dd (by unfold d; omega))
    change PKE.cost (implementation D hD C t) ≤ _
    unfold PKE.cost
    change (keyGenM C t).time + (encryptM C t).time + (D C).time +
      ((keyGenM C t).descLen + (encryptM C t).descLen + (D C).descLen) ≤ (kg+ke+kd)*X C t^d
    change (D C).cost ≤ kd * X C t ^ d at hDec
    simp only [Nat.add_mul]
    unfold Machine.cost at hg hE hDec
    omega

end Foundations.CSM
