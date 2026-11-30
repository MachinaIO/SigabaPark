import Definitions.Def_Foundations_CramerShoup_RedPackSeed
import Definitions.Def_Foundations_CramerShoup_RedCommit

/-! # Complete private-state initialization for all four query machines -/
namespace Foundations.CSM.Ready
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing
open Packed PackSeed
variable (C : CramerShoup.Comp)

noncomputable def ddh (t : ℕ) := (ddhInit C t).andThenLin (wide C (pack C false))
noncomputable def kdf (t : ℕ) := (kdfInit C t).andThenLin (wide C (pack C true))
noncomputable def cipher (t : ℕ) := (cipherInit C t).andThenLin (wide C (pack C true))
noncomputable def tcr := (finishCommit C).andThenLin (wide C (pack C false))

theorem bounded_ddh : Bounded ddh := Bounded.seq bounded_ddhInit (bounded_pack false)
theorem bounded_kdf : Bounded kdf := Bounded.seq bounded_kdfInit (bounded_pack true)
theorem bounded_cipher : Bounded cipher := Bounded.seq bounded_cipherInit (bounded_pack true)
theorem bounded_tcr : Bounded (fun C _ => tcr C) := Bounded.seq bounded_finishCommit (bounded_pack false)

private theorem final_map {S : Type} (D : PMF S) (M : Machine) (f g : S → List Bool)
    (h : ∀ x ∈ D.support, M.run (f x) = PMF.pure (g x)) : (D.map f).bind M.run = D.map g := by
  rw [PMF.bind_map,← PMF.bind_pure_comp]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ h

theorem key_bound (r : CramerShoup.Rest) (b g : ℕ) (k : List Bool)
    (hk : k ∈ (CramerShoup.kReal C r b g).support) : k.length ≤ Sz C := by
  rw [CramerShoup.kReal,← kdf_raw] at hk
  have h := decoded_length _ _ _ hk
  change k.length ≤ Tk C at h
  unfold Sz; omega

noncomputable def fromBase (r : CramerShoup.Rest) (a b g : ℕ) (k : List Bool) :=
  installed C (CramerShoup.pkWord C a r) (ddhState C r a b g k)

noncomputable def fromSeed (r : CramerShoup.Rest) (a b g : ℕ) (z : List Bool) :=
  installed C (CramerShoup.pkWord C a r) (seedState C r a b g z)

theorem run_ddh (hv : C.P.Valid) (t a b g : ℕ) :
    (ddh C t).run (C.P.elt a ++ C.P.elt b ++ C.P.elt g) =
      (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).bind fun r =>
        (CramerShoup.kReal C r b g).map (fromBase C r a b g) := by
  rw [ddh,Machine.run_andThenLin,run_ddhInit C hv,PMF.bind_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro r hr
  exact final_map _ _ _ _ (fun k hk => base C r a b g k (rest_bounds C hv t hr).1 (key_bound C r b g k hk))

theorem run_tcr (hv : C.P.Valid) (t a b g : ℕ) (r : CramerShoup.Rest) (s : List Bool)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support)
    (hs : s ∈ (uniformWord C.pH.keyLen).support) :
    let r' := {r with s := s}
    (tcr C).run (MultiTapeTM.frame s ++ pending C r a b g) =
      (CramerShoup.kReal C r' b g).map (fromBase C r' a b g) := by
  intro r'
  rw [tcr,Machine.run_andThenLin,run_finishCommit C hv t a b g r s hr hs]
  exact final_map _ _ _ _ (fun k hk => base C r' a b g k (BitString.length_of_mem_support_uniformList hs)
    (key_bound C r' b g k hk))

theorem run_kdf (hv : C.P.Valid) (t b : ℕ) (z : List Bool) (hz : z.length = C.pK.zLen) :
    let D := NumberKit.expSampler C.P.q t
    (kdf C t).run (encodeTuple [pwK C,C.P.elt b,z]) =
      (CramerShoup.restLaw C D).bind fun r => D.bind fun a => D.map fun g => fromSeed C r a b g z := by
  intro D
  have hl : C.pK.zLen ≤ (pwK C).length := by simp [pwK,KDF.paramsWord,encodeTuple_cons,encodeTuple_nil,unary]; omega
  have hb : z.length ≤ Sz C := by unfold Sz; omega
  rw [kdf,Machine.run_andThenLin,run_kdfInit C hv t b z hz]
  simp only [PMF.bind_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro r hr
  apply congrArg; funext a
  exact final_map _ _ _ _ (fun g _ => nested_seed C r a b g z (rest_bounds C hv t hr).1 hb)

theorem run_cipher (hv : C.P.Valid) (t : ℕ) (x : List Bool) :
    let D := NumberKit.expSampler C.P.q t
    (cipher C t).run x = (CramerShoup.restLaw C D).bind fun r =>
      D.bind fun a => D.bind fun b => D.map fun g => fromSeed C r a b g [] := by
  intro D
  rw [cipher,Machine.run_andThenLin,run_cipherInit C hv]
  simp only [PMF.bind_bind]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro r hr
  apply congrArg; funext a; apply congrArg; funext b
  exact final_map _ _ _ _ (fun g _ => nested_seed C r a b g [] (rest_bounds C hv t hr).1 (by simp))

end Foundations.CSM.Ready
