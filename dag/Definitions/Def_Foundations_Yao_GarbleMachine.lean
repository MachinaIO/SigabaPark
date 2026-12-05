import Definitions.Def_Foundations_Yao_GarbleBatch

/-! End-to-end randomized garbler. Its only coins generate the wire keys and
type bits, and all PRF calls are made by the shared row machine. -/

namespace Foundations.Yao.GarbleMachine

open SigabaNeo Cslib Garbling

noncomputable def machine (p : Params) (k κ ι : ℕ) (M : Machine) :=
  let B := EvalMachine.fieldBound p k κ ι
  let pw := EvalMachine.pw k κ ι
  (garbleCoinsM p κ).andThenLin ((GarbleBank.machine p κ).andThenLin
    ((GarblePrep.machine p κ ι B pw).andThenLin ((GarbleBatch.machine p k κ ι B M).andThenLin
      (GarblePack.machine p (Select.pairLen (κ+1)) (GarblePack.packBound p κ)))))

theorem run_garble {p : Params} {k κ ι : ℕ} {prf : Impl PRF.sig} {F : List Bool → List Bool → List Bool}
    (hc : PRFComputes (prfParams k κ ι) prf F) (hw : PRF.WellFormed (prfParams k κ ι) prf)
    (f : Circuit) (hf : IsCircuit p f) :
    (machine p k κ ι (prf.machine PRF.Alg.eval)).run (encodeTuple [paramsWord p,encCircuit f]) =
      (garbleLaw p ι κ F f).map packGarble := by
  let B := EvalMachine.fieldBound p k κ ι
  let pw := EvalMachine.pw k κ ι
  have hp : pw.length ≤ B := by dsimp only [B,pw,EvalMachine.fieldBound];omega
  have hi : ι+3 ≤ B := by dsimp only [B,EvalMachine.fieldBound];omega
  have hn : κ+1 ≤ B := by dsimp only [B,EvalMachine.fieldBound];omega
  have hb : GarblePack.packBound p κ ≤ B := by dsimp only [B,EvalMachine.fieldBound];omega
  have hC := (encCircuit_le f hf).trans (show circuitBound p ≤ B by
    apply LE.le.trans _ hb;dsimp only [GarblePack.packBound];omega)
  rw [machine,Machine.run_andThenLin,run_garbleCoinsM p κ f hf,
    ← garbleLaw_coins p ι κ F f,PMF.map_comp,PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro seed hs
  have hseed := BitString.mem_support_uniformList_iff.mp hs
  let ρ := readCoins p κ seed
  have hbank : (encodeTuple (GarblePack.pairBank ρ)).length ≤ B := by
    have h := Glue.length_encodeTuple_eq (GarblePack.pairBank ρ) _ (GarblePack.bankWidths ρ)
    have hl : (GarblePack.pairBank ρ).length = nW p := by simp [GarblePack.pairBank]
    rw [hl] at h
    apply LE.le.trans _ hb; dsimp only [GarblePack.packBound];omega
  have hT : (encodeTuple (GarblePack.honestTables ι F f ρ)).length ≤ B := by
    let ts := GarblePack.honestTables ι F f ρ
    have h := Glue.length_encodeTuple_eq ts (4*(2*(κ+1)+1))
      (GarblePack.tableWidths ι F (fLen_of hc hw) ρ _ 0 (by simp [hf.1]))
    have hl : ts.length = p.gates := (length_tables ..).trans hf.1
    rw [hl] at h
    change (encodeTuple ts).length ≤ B
    apply LE.le.trans _ hb;dsimp only [GarblePack.packBound];omega
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin,GarbleBank.run_machine p κ f hf seed hseed,PMF.pure_bind,
    Machine.run_andThenLin,GarblePrep.run_machine ι B pw f hf ρ hp hi hn hC hbank,PMF.pure_bind,
    Machine.run_andThenLin,GarbleBatch.run_machine hc hw f hf ρ B hn hi hp hC hbank hT,PMF.pure_bind,
    GarblePack.run_garbleFn ι F (fLen_of hc hw) f hf ρ]

end Foundations.Yao.GarbleMachine
