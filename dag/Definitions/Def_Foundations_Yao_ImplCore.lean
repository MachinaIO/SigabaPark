import Definitions.Def_Foundations_Yao_DecodeMachine
import Definitions.Def_Foundations_Yao_GarbleCoins

/-!
# Yao machine assembly

The three token-processing machines are fixed here. The two remaining inputs to
the assembly are the garbling and evaluation machines; the interface specifies
their raw framed output laws on primitive inputs.
-/

namespace Foundations.Yao

open SigabaNeo Garbling

def packGarble (g : Garbled) : List Bool := encodeTuple [g.1,g.2.1,g.2.2]

noncomputable def implCore (p : Params) (κ : ℕ) (G E : Machine) (hE : E.Deterministic) :
    Impl sig where
  machine := ![G, Select.machine true (paramsWord p) (κ+1) (p.inputs+1), E,
    DecodeMachine.machine (paramsWord p) (κ+1) p.outputs,
    Select.machine false (paramsWord p) (κ+1) p.outputs]
  deterministic a ha := by
    fin_cases a
    · contradiction
    · exact Select.deterministic_machine true (paramsWord p) (κ+1) (p.inputs+1)
    · exact hE
    · exact DecodeMachine.deterministic_machine (paramsWord p) (κ+1) p.outputs
    · exact Select.deterministic_machine false (paramsWord p) (κ+1) p.outputs

theorem lawsC_implCore (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (G E : Machine) (hE : E.Deterministic)
    (hG : ∀ f, IsCircuit p f → G.run (encodeTuple [paramsWord p,encCircuit f]) =
      (garbleLaw p ι κ F f).map packGarble)
    (hEval : ∀ f, IsCircuit p f → ∀ (ρ : Rand p κ) x, IsInput p x →
      let g := garbleFn p ι F f ρ
      let X := encodeFn p g.2.1 x
      E.run (encodeTuple [paramsWord p,g.1,X]) = PMF.pure (encodeTuple [evalFn p ι κ F g.1 X])) :
    LawsC p ι κ F (implCore p κ G E hE) where
  garble f hf := by
    unfold Garbling.garble Impl.run
    change ((G.run _).map (decodeTuple 3)).map _ = _
    rw [hG f hf, PMF.map_comp, PMF.map_comp]
    convert PMF.map_id (garbleLaw p ι κ F f) using 1
    congr 1
    funext g
    have h := decodeTuple_encodeTuple [g.1,g.2.1,g.2.2]
    change decodeTuple 3 (packGarble g) = _ at h
    simp [Function.comp_def,h]
  encode f hf g hg x hx := by
    rw [garbleLaw,PMF.support_map] at hg
    obtain ⟨ρ,_,rfl⟩ := hg
    rw [Garbling.encode,Glue.out1_eq_map _ _ rfl]
    change ((Select.machine true _ _ _).run _).map _ = _
    rw [Select.run_encode F f ρ x hx,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  eval f hf g hg x hx := by
    rw [garbleLaw,PMF.support_map] at hg
    obtain ⟨ρ,_,rfl⟩ := hg
    rw [Garbling.eval,Glue.out1_eq_map _ _ rfl]
    change (E.run _).map _ = _
    rw [hEval f hf ρ x hx,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  decode f hf g hg Y := by
    rw [garbleLaw,PMF.support_map] at hg
    obtain ⟨ρ,_,rfl⟩ := hg
    rw [Garbling.decode,Glue.out1_eq_map _ _ rfl]
    change ((DecodeMachine.machine _ _ _).run _).map _ = _
    rw [DecodeMachine.run_decode F f hf ρ Y,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  reverse f hf g hg y hy := by
    rw [garbleLaw,PMF.support_map] at hg
    obtain ⟨ρ,_,rfl⟩ := hg
    rw [Garbling.reverse,Glue.out1_eq_map _ _ rfl]
    change ((Select.machine false _ _ _).run _).map _ = _
    rw [Select.run_reverse F f hf ρ y hy,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]

theorem cost_implCore (p : Params) (κ : ℕ) (G E : Machine) (hE : E.Deterministic) :
    Garbling.cost (implCore p κ G E hE) = G.cost + E.cost +
      (Select.machine true (paramsWord p) (κ+1) (p.inputs+1)).cost +
      (DecodeMachine.machine (paramsWord p) (κ+1) p.outputs).cost +
      (Select.machine false (paramsWord p) (κ+1) p.outputs).cost := by
  let S := Select.machine true (paramsWord p) (κ+1) (p.inputs+1)
  let D := DecodeMachine.machine (paramsWord p) (κ+1) p.outputs
  let R := Select.machine false (paramsWord p) (κ+1) p.outputs
  change G.time + S.time + E.time + D.time + R.time +
    (G.descLen + S.descLen + E.descLen + D.descLen + R.descLen) =
      G.cost + E.cost + S.cost + D.cost + R.cost
  unfold Machine.cost
  ac_rfl

end Foundations.Yao
