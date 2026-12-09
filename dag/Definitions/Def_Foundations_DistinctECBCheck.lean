import Definitions.Def_Foundations_DistinctECBDomain
import Definitions.Def_Foundations_DistinctECBAdmission

/-! Link the uniform tape verifier to the dependent embedding returned by the
actual one-challenge ECB game. -/
namespace Foundations.DistinctECBCheck
open SigabaNeo Cslib DistinctECB.Game PRFOutputBlocks DistinctECBAdmission

theorem canonical {n : ℕ} (xs : List (List Bool)) (hw : ∀ x∈xs,x.length=n) (hd : xs.Nodup) :
    ∃ e : Fin xs.length ↪ BitString n, points e=xs := by
  let f := fun i : Fin xs.length => PRF.wordFun n (xs.get i)
  have re (i : Fin xs.length) : PRF.funWord (f i)=xs.get i := by
    dsimp only [f]
    rw [←hw _ (List.get_mem ..)]
    exact PRF.funWord_wordFun _
  have inj : Function.Injective f := by
    intro i j h
    apply List.nodup_iff_injective_get.mp hd
    exact (re i).symm.trans ((congrArg PRF.funWord h).trans (re j))
  let e : Fin xs.length ↪ BitString n := ⟨f,inj⟩
  refine ⟨e,?_⟩
  change List.ofFn (fun i => PRF.funWord (f i))=xs
  simp_rw [re]
  simp

theorem accepts (n L : ℕ) (hn : 0<n) (w : List Bool) :
    valid n L w=true ↔ (check n L w).isSome := by
  rw [domain _ _ hn]
  constructor
  · rintro ⟨xs,rfl,hL,hw,hd⟩
    obtain ⟨e,he⟩ := canonical xs hw hd
    rw [←he,check_complete n L xs.length hn hL e]
    rfl
  · intro h
    obtain ⟨⟨t,e⟩,he⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨ht,hm⟩ := check_sound _ _ _ _ he
    refine ⟨points e,hm,by simpa [points] using ht,?_,?_⟩
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact PRF.funWord_length _
    · apply List.nodup_ofFn_ofInjective
      intro i j heq
      apply e.injective
      simpa [PRF.wordFun_funWord] using congrArg (PRF.wordFun n) heq

theorem machine_check (n L T : ℕ) (hn : 0<n) (w : List Bool) (hw : w.length≤T) :
    (machine n L T).run w=PMF.pure [(check n L w).isSome] := by
  rw [law _ _ _ _ hw]
  have e := accepts n L hn w
  cases a : valid n L w <;> cases b : (check n L w).isSome <;> simp_all

end Foundations.DistinctECBCheck
