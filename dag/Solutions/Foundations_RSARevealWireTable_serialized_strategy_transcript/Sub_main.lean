import Definitions.Def_Foundations_RSARevealWireTable

open Foundations Foundations.RSARevealWireTable SigabaNeo SigabaNeo.Lattices.Algo Cslib Foundations.RevealInversion Foundations.RSARevealResidues
open Foundations.RSARevealAccepted (flags replies image)

theorem solution {N n : ℕ} [NeZero n] (w e : ℕ) (hw : n≤2^w)
    (A : Strategy (Fin N) (ZMod n) (ZMod n)) (y : ZMod n) (m : Fin N → Bool) (z : Fin N → ZMod n) (t : ℕ) :
    let vals:=List.ofFn fun i=>(z i).val
    let ms:=List.ofFn m
    let ys:=exposed e y z m
    (flags ms).map (image w e n y.val vals)=List.ofFn (fun i=>toBits w (ys i).val) ∧
    ProbOracleComp.runWith (fun (q : Fin 1 × (List Bool)) (_ : Unit)=>PMF.pure (RSARevealRuntime.get q.2 0 (replies w vals ms),()))
      (RSARevealStrategyWire.play w A ys t []) ()=PMF.pure
      (RSARevealStrategyWire.parseOutput w (run A ys (hidden m z) t []),()) := by
  exact Foundations.RSARevealWireTable.execution w e hw A y m z t
