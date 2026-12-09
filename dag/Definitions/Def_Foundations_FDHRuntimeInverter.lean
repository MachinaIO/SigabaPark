import Definitions.Def_Foundations_FDHRuntimeDriver
import Definitions.Def_Foundations_FDHRuntimeWires
import Definitions.Def_Foundations_Impl_GGM_Extract

/-! # Closing a dynamic FDH driver over a runtime TDF challenge
A native initializer translates the TDF view to the persistent state; a
hidden input port starts the signature client, and the final native decoder
returns its forgery component. Only local port and initializer laws enter
the driver theorem. -/
namespace Foundations.FDHRuntimeInverter
open SigabaNeo SigabaNeo.Inline Cslib ROM FDHRuntimeDriver
noncomputable def machine (init : Machine) (M : Ports) (A : Machine 2) (U S L : ℕ) :=
  let D := core M A U S L
  ((init.andThenLin D).andThenLin (GGMExt.extM D.time)).andThenLin (FDHRuntimeWires.decoder A.time)

private theorem terminal {V : Type} (init D extract decode : Machine) (N : ℕ) (input state : Word)
    (μ : PMF (Word × V)) (enc : V → Word) (install : init.run input=PMF.pure state)
    (exec : D.run state=μ.map (fun r => pairOut r.1 (enc r.2)))
    (size : ∀ r∈μ.support,r.1.length≤N)
    (first : ∀ o u : Word,(pairOut o u).length≤D.time → extract.run (pairOut o u)=PMF.pure o)
    (second : ∀ o : Word,o.length≤N → decode.run o=PMF.pure (FDHDynamicExtraction.candidate o)) :
    (((init.andThenLin D).andThenLin extract).andThenLin decode).run input =
      μ.map (fun r => FDHDynamicExtraction.candidate r.1) := by
  rw [Machine.run_andThenLin,Machine.run_andThenLin,Machine.run_andThenLin,install,PMF.pure_bind,
    exec,PMF.bind_map,PMF.bind_bind,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have mem : pairOut r.1 (enc r.2)∈(D.run state).support := by
    rw [exec];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
  dsimp only [Function.comp_apply]
  rw [first _ _ (ElGamalM.length_le_time_of_mem D _ _ mem),PMF.pure_bind,second _ (size r hr)]

theorem run {V : Type} (init : Machine) (M : Ports) (A : Machine 2) (U S L : ℕ)
    (O : Fin 2 × Word → StateT V PMF Word) (source enc : V → Word) (Good : V → Prop)
    (s : V) (input : Word) (install : init.run input=PMF.pure (enc s)) (ok : Good s)
    (bounded : ∀ v,Good v → (enc v).length≤S) (fetch : (source s).length≤U)
    (real : ∀ j (q : Word) v,q.length≤(QFetchU.machine [] U A).time → Good v →
      (M j).run (encodeTuple [q,enc v])=(joint O source (j,q) v).map (fun r => encodeTuple [r.1,enc r.2]))
    (keep : ∀ j (q : Word) v,q.length≤(QFetchU.machine [] U A).time → Good v →
      ∀ r∈(joint O source (j,q) v).support,Good r.2 ∧ r.1.length≤L) :
    (machine init M A U S L).run input=(A.runWith O (source s) s).map (fun r => FDHDynamicExtraction.candidate r.1) := by
  let D := core M A U S L
  exact terminal init D (GGMExt.extM D.time) (FDHRuntimeWires.decoder A.time) A.time input (enc s) _ enc install
    (FDHRuntimeDriver.run M A U S L O source enc Good s ok bounded fetch real keep)
    (fun r hr => A.machine.length_output_runOracle_le _ _ _ _ _ _ hr)
    (GGMExt.run_extM D.time) (FDHRuntimeWires.decoded A.time)

theorem cost (init : Machine) (M : Ports) (A : Machine 2) (U S L : ℕ) :
    let D := core M A U S L
    (machine init M A U S L).cost≤500000*(500000*(500000*init.cost*D.cost)*(GGMExt.extM D.time).cost)*(FDHRuntimeWires.decoder A.time).cost := by
  intro D
  apply (Machine.cost_andThenLin_le_mul ..).trans
  gcongr
  apply (Machine.cost_andThenLin_le_mul ..).trans
  gcongr
  exact Machine.cost_andThenLin_le_mul ..
end Foundations.FDHRuntimeInverter
