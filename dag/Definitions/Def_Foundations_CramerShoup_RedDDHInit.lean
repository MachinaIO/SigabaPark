import Definitions.Def_Foundations_CramerShoup_RedChallenge

/-! # The full private initialization of the DDH wrapper

From just the three DDH group words, the machine samples the secret state and
produces the joint law of the symmetric key, public key, retained secret state,
public challenge coordinates and authentication tag used by the DDH game.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

noncomputable def ddhKey := (challengeBody C).andThenLin (normCall C (C.h.machine KDF.Alg.eval))
noncomputable def ddhInit (t : ℕ) := (ddhPublic C t).andThenLin (ddhKey C)

theorem bounded_ddhInit : Bounded ddhInit :=
  Bounded.seq bounded_ddhPublic (Bounded.seq bounded_challengeBody
    (bounded_normCall _ (fun C t => (component_costs C t).2.1)))

noncomputable def ddhState (r : CramerShoup.Rest) (α β γ : ℕ) (k : List Bool) :=
  let v := C.P.elt β
  let w := C.P.elt γ
  encodeTuple [k,CramerShoup.pkWord C α r,redContext C r v w,v,w,CramerShoup.zpOf C r β γ]

theorem run_ddhKey (hv : C.P.Valid) (t α β γ : ℕ) (r : CramerShoup.Rest)
    (hr : r ∈ (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).support) :
    (ddhKey C).run (encodeTuple [CramerShoup.pkWord C α r,redContext C r (C.P.elt β) (C.P.elt γ)]) =
      (CramerShoup.kReal C r β γ).map (ddhState C r α β γ) := by
  obtain ⟨hs,ha,hb,h1,h2,h3,h4⟩ := rest_bounds C hv t hr
  let v := C.P.elt β
  let w := C.P.elt γ
  let pk := CramerShoup.pkWord C α r
  let z := pairPower C v w r.σ r.τ
  have dv : v.length = C.P.width := length_elt _
  have dw : w.length = C.P.width := length_elt _
  have hsz : C.pH.keyLen + C.P.width + (pwK C).length + Tk C + 1 ≤ Sz C := by unfold Sz; omega
  have hp : pk.length ≤ 16*Sz C := by
    simp [pk,CramerShoup.pkWord,encodeTuple_cons,encodeTuple_nil,length_elt,hs]; omega
  have hz : z = C.P.elt (CramerShoup.fE C r β γ) := by
    rw [CramerShoup.fE,elt_mod_q hv]
    exact pairPower_elt C hv β γ _ _ ha hb
  have htag := red_tag C hv r β γ h1 h2 h3 h4
  have taglen : (tagWord C r v w).length = C.P.width := length_toBits _ _
  have hc : (redContext C r v w).length ≤ Nb C := by
    simp [redContext,st,encodeTuple_cons,encodeTuple_nil,length_toBits,ex,hs,dv,dw,Nb,W,DHM.DHImpl.W]; omega
  change (ddhKey C).run (encodeTuple [pk,redContext C r v w]) = _
  rw [ddhKey,Machine.run_andThenLin,run_challengeBody C hv r β γ pk hs hp,PMF.pure_bind]
  change (normCall C _).run (encodeTuple (encodeTuple [pwK C,v,z] ::
    [pk,redContext C r v w,v,w,tagWord C r v w])) = _
  rw [run_normCall,kdf_raw,hz,htag]
  · rfl
  · simp [encodeTuple_cons,encodeTuple_nil,length_elt,dv,dw,hz,htag,nn,Nb] at *; omega
  · change Tk C ≤ Nb C; unfold Nb; omega

private theorem sampleBind {R : Type} (M N : Machine) (x : List Bool) (μ : PMF R)
    (f : R → List Bool) (g : R → PMF (List Bool)) (hM : M.run x = μ.map f)
    (hN : ∀ r ∈ μ.support, N.run (f r) = g r) :
    (M.andThenLin N).run x = μ.bind g := by
  rw [Machine.run_andThenLin,hM,PMF.bind_map]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ hN

theorem run_ddhInit (hv : C.P.Valid) (t α β γ : ℕ) :
    (ddhInit C t).run (C.P.elt α ++ C.P.elt β ++ C.P.elt γ) =
      (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).bind fun r =>
        (CramerShoup.kReal C r β γ).map (ddhState C r α β γ) :=
  sampleBind (ddhPublic C t) (ddhKey C) _ _ _ _ (run_ddhPublic C hv t α β γ)
    (run_ddhKey C hv t α β γ)

end Foundations.CSM
