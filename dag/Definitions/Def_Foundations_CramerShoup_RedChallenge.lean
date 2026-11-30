import Definitions.Def_Foundations_CramerShoup_RedChallengeFields

/-! # Challenge authentication and the DDH reduction's symmetric key

The same state of the secret hash and exponent tape determines both the tag and
the KDF input. Neither of the supplied challenge coordinates is decoded to a
discrete logarithm.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
variable (C : CramerShoup.Comp)

theorem red_tag (hv : C.P.Valid) (r : CramerShoup.Rest) (β γ : ℕ)
    (ha : r.σ₁ < C.P.q) (hb : r.τ₁ < C.P.q) (hc : r.σ₂ < C.P.q) (hd : r.τ₂ < C.P.q) :
    tagWord C r (C.P.elt β) (C.P.elt γ) = CramerShoup.zpOf C r β γ := by
  let d := val (CramerShoup.dig C r.s (encodeTuple [C.P.elt β,C.P.elt γ]))
  rw [tagWord,pairPower_elt C hv β γ _ _ ha hb,pairPower_elt C hv β γ _ _ hc hd,
    powerWord_elt C hv,CramerShoup.zpOf,CramerShoup.fpE,CramerShoup.rhoOf,digestVal_eq]
  change C.P.elt (β*r.σ₁+γ*r.τ₁+(β*r.σ₂+γ*r.τ₂)*d) =
    C.P.elt ((β*(r.σ₁+d % C.P.q*r.σ₂)+γ*(r.τ₁+d % C.P.q*r.τ₂))%C.P.q)
  rw [← elt_mod_q hv (β*r.σ₁+γ*r.τ₁+(β*r.σ₂+γ*r.τ₂)*d)]
  congr 1
  rw [show β*r.σ₁+γ*r.τ₁+(β*r.σ₂+γ*r.τ₂)*d = β*(r.σ₁+d*r.σ₂)+γ*(r.τ₁+d*r.τ₂) by ring]
  exact ((Nat.ModEq.refl β).mul ((Nat.ModEq.refl _).add ((Nat.mod_modEq _ _).symm.mul_right _))).add
    ((Nat.ModEq.refl γ).mul ((Nat.ModEq.refl _).add ((Nat.mod_modEq _ _).symm.mul_right _)))

noncomputable def challengeTable (r : CramerShoup.Rest) (v w pk : List Bool) :=
  let d := CramerShoup.dig C r.s (encodeTuple [v,w])
  let first := fun a => powerWord C (C.P.elt 0) v (ex C a)
  let second := fun a b => pairPower C v w a b
  [tagWord C r v w,second r.σ₂ r.τ₂,first r.σ₂,second r.σ₁ r.τ₁,first r.σ₁,
   second r.σ r.τ,first r.σ,qPower C w,qPower C v,d] ++ redArgs C r v w pk

noncomputable def challengeBody := ((challengeHashFields C).machine C).andThenLin
  ((normCall C (C.hH.machine TCRHash.Alg.hash)).andThenLin
    ((chain_vq C).andThenLin ((challengeKdfFields C).machine C)))

theorem bounded_challengeBody : Bounded (fun C _ => challengeBody C) :=
  Bounded.seq bounded_challengeHashFields (Bounded.seq (bounded_normCall _ (fun C t => (component_costs C t).1))
    (Bounded.seq bounded_chain_vq bounded_challengeKdfFields))

theorem run_challengeBody (hv : C.P.Valid) (r : CramerShoup.Rest) (β γ : ℕ) (pk : List Bool)
    (hs : r.s.length = C.pH.keyLen) (hp : pk.length ≤ 16*Sz C) :
    let v := C.P.elt β
    let w := C.P.elt γ
    let z := pairPower C v w r.σ r.τ
    (challengeBody C).run (encodeTuple [pk,redContext C r v w]) =
      PMF.pure (encodeTuple [encodeTuple [pwK C,v,z],pk,redContext C r v w,v,w,tagWord C r v w]) := by
  intro v w z
  let d := CramerShoup.dig C r.s (encodeTuple [v,w])
  have hv' : v.length = C.P.width := length_elt _
  have hw' : w.length = C.P.width := length_elt _
  have hd : d.length ≤ Th C := digest_length C _ _ _
  have hpE : 1 ≤ (pwE C).length := by simp [pwE,PKE.paramsWord,encodeTuple_cons,encodeTuple_nil]; omega
  have sz : C.P.width + C.pH.keyLen + (pwH C).length + Th C + 2 ≤ Sz C := by unfold Sz; omega
  have e (a : ℕ) : (ex C a).length ≤ 16*Sz C := by simp [ex,length_toBits,W,DHM.DHImpl.W]; omega
  have hc : (redContext C r v w).length ≤ 16*Sz C := by
    simp [redContext,st,encodeTuple_cons,encodeTuple_nil,ex,length_toBits,hs,hv',hw',W,DHM.DHImpl.W]; omega
  have ha : Fits C (redArgs C r v w pk) := by
    intro x hx; simp [redArgs] at hx
    rcases hx with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> first | apply e | omega
  have hin : (encodeTuple (redHashArg C r v w :: redArgs C r v w pk)).length ≤ nn C := by
    apply fits_input C (fits_cons C _ ha) (by simp [redArgs])
    simp [redHashArg,encodeTuple_cons,encodeTuple_nil,hs,hv',hw']; omega
  have hchain : (chain_vq C).run (encodeTuple (d :: redArgs C r v w pk)) =
      PMF.pure (encodeTuple (challengeTable C r v w pk)) :=
    run_chain C hv d v w (ex C r.σ) (ex C r.τ) (ex C r.σ₁) (ex C r.τ₁)
      (ex C r.σ₂) (ex C r.τ₂) pk (redContext C r v w) (residue_elt C hv β) (residue_elt C hv γ)
      (fits_cons C (by omega) ha)
  have ht : Fits C (challengeTable C r v w pk) := by
    intro x hx; rcases List.mem_append.mp hx with hx|hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h <;> rw [h]
      all_goals try simp only [tagWord,pairPower,powerWord,qPower,length_toBits]
      all_goals first | omega | change d.length ≤ _; omega
    · exact ha _ hx
  rw [challengeBody,Machine.run_andThenLin,run_challengeHashFields C r v w pk hs hv' hw' hp,PMF.pure_bind,
    Machine.run_andThenLin,run_normCall C _ _ _ hin (by change Th C ≤ Nb C; unfold Nb; omega),
    show ((C.hH.machine TCRHash.Alg.hash).run (redHashArg C r v w)).map StreamCipher.dec1 = PMF.pure d from hash_raw C _ _ _,
    PMF.pure_map,PMF.pure_bind,Machine.run_andThenLin,hchain,PMF.pure_bind]
  exact run_challengeKdfFields C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ht hv' (length_toBits _ _)

end Foundations.CSM
