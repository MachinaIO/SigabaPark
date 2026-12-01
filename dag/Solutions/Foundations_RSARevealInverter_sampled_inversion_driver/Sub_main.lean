import Definitions.Def_Foundations_RSARevealInverter

open Foundations Foundations.RSARevealInverter SigabaNeo SigabaNeo.Lattices.Algo

theorem solution (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T n y : ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (hy : y<n) (hb : b<n) :
    let w:=2*rp.primeBits
    (inverter A rp bs b T ms).run (RSABlinderTrial.input w n y)=
      (RevocationTree.Batch.allCalls (RSARevealRetryMachine.machine w rp.e b T) (ms.map (RSARevealTableMachine.argWord w n y))).bind
        (fun rs => if []∈rs then PMF.pure [] else (post A rp bs ms).run (encodeTuple (toBits w n::toBits w y::rs))) := by
  exact Foundations.RSARevealInverter.driver A rp bs b T n y ms hn hw hy hb
