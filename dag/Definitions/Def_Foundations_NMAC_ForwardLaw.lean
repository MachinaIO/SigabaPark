import Definitions.Def_Foundations_NMAC_ReplyClock
import Definitions.Def_Foundations_HMAC_RedInput

/-! # Simulation law for the NMAC outer-PRF forwarding reduction

A private key is sampled at the first adversary query and retained for all
later queries. The reduction only needs the observable prefix of an arbitrary
host reply. These two transformations preserve the complete output law. -/
namespace Foundations.NMAC.Forward
open SigabaNeo Cslib

noncomputable def keys (k : ℕ) : Option (List Bool) → PMF (List Bool)
  | none => uniformWord k
  | some a => PMF.pure a

noncomputable def lazyO (k T : ℕ) (h : List Bool → List Bool → List Bool)
    (q : Fin 1 × List Bool) (st : Option (List Bool)) :=
  (keys k st).map fun a => ((h a q.2).take T,some a)

noncomputable def constantO (h : List Bool → List Bool) (q : Fin 1 × List Bool) (_ : Unit) :=
  PMF.pure (h q.2,())

private theorem finite_obs (h : List Bool → List Bool) (A : Machine 1) (pw : List Bool) :
    A.runWith (constantO h) pw () = ProbOracleComp.runWith
      (constantO (fun q => (h q).take A.time)) (PairPrefix.finiteProgram A pw) () := by
  have hh := ProbOracleComp.runWith_map_response_state (spec := PairPrefix.QSpec) (spec' := PairPrefix.QSpec)
    (fun _ => List.take A.time) (constantO h) (constantO (fun q => (h q).take A.time)) id
    (fun q s => by simp [constantO]) (PairPrefix.finiteProgram A pw) ()
  change (ProbOracleComp.runWith _ (ProbOracleComp.simulate (PairPrefix.truncateCall A.time) _) ()).map _ = _ at hh
  rw [PairPrefix.simulate_finite] at hh
  change (A.runWith (constantO h) pw ()).map id = _ at hh
  rwa [PMF.map_id] at hh

theorem truncate (h : List Bool → List Bool) (A : Machine 1) (pw : List Bool) :
    A.runWith (constantO (fun q => (h q).take A.time)) pw () = A.runWith (constantO h) pw () := by
  rw [finite_obs,finite_obs h]
  simp [List.take_take]

theorem lazy_law (k : ℕ) (h : List Bool → List Bool → List Bool) (A : Machine 1) (pw : List Bool) :
    (A.runWith (lazyO k A.time h) pw none).map Prod.fst =
      (uniformWord k).bind fun a => (A.runWith (constantO (h a)) pw ()).map Prod.fst := by
  let O := fun (q : Fin 1 × List Bool) (a : List Bool) => PMF.pure ((h a q.2).take A.time,a)
  have step (q : Fin 1 × List Bool) (s : Option (List Bool)) :
      (lazyO k A.time h q s).bind (fun (v,s') => (keys k s').map (v,·)) = (keys k s).bind (O q) := by
    simp [lazyO,PMF.bind_map,keys,O,Function.comp_def]
  have he := GGM.runWith_simulation_of_invariant (lazyO k A.time h) O (keys k) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun q s _ => step q s) (A.machine.runOracle A.time pw) none trivial
  have hf := congrArg (PMF.map Prod.fst) he
  rw [GGM.map_fst_bind_relate,PMF.map_bind] at hf
  apply hf.trans
  apply Probability.PMF.bind_congr_on_support
  intro a _
  have hs := ProbOracleComp.runWith_map_state_of_invariant O
    (constantO (fun q => (h a q).take A.time)) (fun _ => ()) (fun b => b = a)
    (fun q b hb v b' hv => by simpa [O,hb] using (congrArg Prod.snd ((PMF.mem_support_pure_iff ..).mp hv)))
    (fun q b hb => by subst b; simp [O,constantO]) (A.machine.runOracle A.time pw) a rfl
  have hx := congrArg (PMF.map Prod.fst) hs
  rw [PMF.map_comp] at hx
  change _ = (A.runWith (constantO (fun q => (h a q).take A.time)) pw ()).map Prod.fst at hx
  rw [truncate] at hx
  exact hx

noncomputable def answer (p : PrefixFreePRF.Params) (pad : List Bool)
    (F : List Bool → List Bool → List Bool) (V : List Bool → List Bool) := fun k q => HMAC.RedInput.answer p
      (fun xs => V (hashH pad F k xs)) q

theorem vlOut_lazy (s k n m s' : ℕ) (pad : List Bool) (F : List Bool → List Bool → List Bool)
    (V : List Bool → List Bool) (A : Machine 1) :
    (A.runWith (lazyO k A.time (answer (pN s k n m s') pad F V))
      (PrefixFreePRF.paramsWord (pN s k n m s')) none).map Prod.fst =
      (uniformWord k).bind fun a => vlOut s k n m s' (fun xs => PMF.pure (V (hashH pad F a xs))) A := by
  rw [lazy_law]
  apply Probability.PMF.bind_congr_on_support
  intro a _
  exact (HMAC.RedInput.vl_stateless ..).symm

end Foundations.NMAC.Forward
