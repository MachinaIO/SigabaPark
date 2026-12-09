import Definitions.Def_Foundations_Yao_MaskLoop
import Definitions.Def_Foundations_GlueP

/-!
# Garbler randomness and table assembly

The garbler's first machine reads the primitive input, retains the circuit, and
samples a word containing one permutation bit and two keys per wire. Its bit
coordinates biject with Yao.Rand, giving the exact garbling law. The pure table
assembly below identifies the eight-mask batch output with every row of garbleFn.
-/

namespace Foundations.Yao

open SigabaNeo SigabaNeo.Tape Cslib Garbling GlueP GGMHM

def coinCount (p : Params) (κ : ℕ) := nW p + nW p * (κ + κ)

/-- First the permutation bits, then two consecutive key words for each wire. -/
def coinEquiv (p : Params) (κ : ℕ) : (Fin (coinCount p κ) → Bool) ≃ Rand p κ :=
  (Fin.appendEquiv (nW p) (nW p * (κ+κ))).symm.trans (Equiv.prodCongr (Equiv.refl _)
    (((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)).trans
      (Equiv.arrowCongr (Equiv.refl _) ((Fin.appendEquiv κ κ).symm.trans
        (Equiv.boolArrowEquivProd _).symm))))

def readCoins (p : Params) (κ : ℕ) (seed : List Bool) : Rand p κ :=
  coinEquiv p κ (PRF.wordFun (coinCount p κ) seed)

theorem uniform_readCoins (p : Params) (κ : ℕ) :
    (uniformWord (coinCount p κ)).map (readCoins p κ) = unif (Rand p κ) := by
  unfold uniformWord BitString.uniformList
  rw [PMF.map_comp]
  convert Probability.PMF.uniformOfFintype_map_equiv (coinEquiv p κ) using 1
  congr 1
  funext x
  exact congrArg (coinEquiv p κ) (PRF.wordFun_funWord x)

theorem garbleLaw_coins (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool) (f : Circuit) :
    (uniformWord (coinCount p κ)).map (fun seed => garbleFn p ι F f (readCoins p κ seed)) =
      garbleLaw p ι κ F f := by
  change _ = (unif (Rand p κ)).map (garbleFn p ι F f)
  rw [← uniform_readCoins p κ, PMF.map_comp]
  rfl

def circuitBound (p : Params) :=
  2 * (p.gates * (6*nW p + 3)) + 2 * (p.outputs * (2*nW p + 1)) + 2

theorem encCircuit_le {p : Params} (f : Circuit) (hf : IsCircuit p f) :
    (encCircuit f).length ≤ circuitBound p := by
  have hg := length_encGates_le (m := nW p) f.gates
    (fun g hm => ⟨(hf.2.1 g hm).1.le,(hf.2.1 g hm).2.le⟩)
  rw [hf.1] at hg
  have ho := Glue.length_encodeTuple_le (f.outs.map unary) (nW p) (by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    simpa [unary] using (hf.2.2.2 u hu).le)
  rw [List.length_map,hf.2.2.1] at ho
  change (encodeTuple [encGates f.gates, encodeTuple (f.outs.map unary)]).length ≤ _
  rw [PRFMAC.length_two]
  unfold circuitBound
  omega

def coinInputBound (p : Params) := 2*(paramsWord p).length + 2*circuitBound p + 2

noncomputable def garbleCoinsM (p : Params) (κ : ℕ) : Machine :=
  parseCM [1,2] (coinCount p κ) (frmL 41 (max (circuitBound p) (coinCount p κ)) [2,38])
    (coinInputBound p + 1) (coinInputBound p)

theorem run_garbleCoinsM (p : Params) (κ : ℕ) (f : Circuit) (hf : IsCircuit p f) :
    (garbleCoinsM p κ).run (encodeTuple [paramsWord p, encCircuit f]) =
      (uniformWord (coinCount p κ)).map fun seed => encodeTuple [encCircuit f, seed] := by
  have hfL := encCircuit_le f hf
  rw [garbleCoinsM, run_parseCM _ (by unfold Reserved; decide) _ _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl | rfl <;> unfold coinInputBound <;> omega)
    (by rw [PRFMAC.length_two]; unfold coinInputBound; omega)]
  apply Probability.PMF.map_congr_on_support
  intro c hc
  have hcL : c.length = coinCount p κ := BitString.mem_support_uniformList_iff.mp hc
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp [ld,updApp] <;> omega)]
  simp [ld,updApp]

theorem cost_garbleCoinsM (p : Params) (κ : ℕ) :
    (garbleCoinsM p κ).cost ≤ KM * (coinInputBound p + 2*(8*(coinInputBound p+1)+2) +
      3*coinCount p κ + (2*(5 * max (circuitBound p) (coinCount p κ)+2)+1) + 3)^2 := by
  simpa only [garbleCoinsM,pcount_frmL,List.length_cons,List.length_nil] using
    cost_parseCM_le [1,2] (coinCount p κ) (lf_frmL 41 (max (circuitBound p) (coinCount p κ)) [2,38])
      (coinInputBound p+1) (coinInputBound p)

/-- Assemble gate rows from the masks printed by the PRF queue. -/
def collectTables {p : Params} {κ : ℕ} (ρ : Rand p κ) :
    ℕ → GateList → List (List Bool) → List (List Bool)
  | j,g :: gs,m0::m1::m2::m3::m4::m5::m6::m7::ms =>
    let R := rOf ρ
    let T := tokOf R (kOf ρ)
    let mk := fun (a b : Bool) m m' => xorW (xorW m m')
      (T (p.inputs+1+j) (!(xor a (R (rd p.inputs j g.1)) && xor b (R (rd p.inputs j g.2)))))
    encodeTuple [mk false false m0 m1, mk false true m2 m3,
      mk true false m4 m5, mk true true m6 m7] :: collectTables ρ (j+1) gs ms
  | _,_,_ => []

theorem collectTables_calls {p : Params} {κ : ℕ} (ι : ℕ) (F : List Bool → List Bool → List Bool)
    (ρ : Rand p κ) (j : ℕ) (gs : GateList) :
    collectTables ρ j gs ((MaskLoop.calls ι ρ j gs).map fun u => F u.1 u.2) =
      tables ι p.inputs (rOf ρ) (fun w u z => F (kOf ρ w u) z)
        (tokOf (rOf ρ) (kOf ρ)) (fun _ _ => false) j gs := by
  induction gs generalizing j with
  | nil => rfl
  | cons g gs ih =>
    change _ :: collectTables ρ (j+1) gs _ = _ :: _
    exact congrArg (List.cons _) (ih (j+1))

end Foundations.Yao
