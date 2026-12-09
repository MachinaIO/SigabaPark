import Definitions.Def_Foundations_RSARevealTypedClient

open Foundations Foundations.RSARevealTypedClient SigabaNeo SigabaNeo.Lattices.Algo Cslib Foundations.RevealInversion Foundations.RSARevealResidues
open Foundations.RSARevealAccepted (flags replies image)

theorem solution {N n : ℕ} [NeZero n] (A : Machine 1) (w t e : ℕ) (hw : n≤2^w)
    (S : Strategy (Fin N) (ZMod n) (ZMod n)) (law : Implements A w t S)
    (m : Fin N → Bool) (y : ZMod n) (zs : List ℕ) (len : zs.length=N) (small : ∀ z∈zs,z<n) :
    let z:=residues (N:=N) (n:=n) zs
    let ms:=List.ofFn m
    let pub:=encodeTuple ((flags ms).map (image w e n y.val zs))
    A.runWith (fun q (_ : Unit)=>PMF.pure (RSARevealRuntime.get q.2 0 (replies w zs ms),())) pub ()=
      PMF.pure (RSARevealStrategyWire.parseOutput w (run S (exposed e y z m) (RSARevealWireTable.hidden m z) t []),()) := by
  exact Foundations.RSARevealTypedClient.packet A w t e hw S law m y zs len small
