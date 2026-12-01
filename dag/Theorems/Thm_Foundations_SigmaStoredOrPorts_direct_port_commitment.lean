import Definitions.Def_Foundations_SigmaStoredOrPorts

namespace Foundations.SigmaStoredOrPorts
open SigabaNeo Cslib IDHostCircuit SigmaStoredOrCapture
open SigmaOrRawFields (domain)

theorem direct_port_commitment (T L : ℕ) (ch : Fin 3) (q base t r : Wd) (hq : q.length≤T) (ht : t.length≤T) (hr : r.length≤L) :
    (after T L base.length ch).run (IDContinuationRun.packed q (encodeTuple [base,t]) r)=
      PMF.pure (encodeTuple [r,encodeTuple [base,store ch q t r]]) := by
  apply Foundations.SigmaStoredOrPorts.result <;> assumption

end Foundations.SigmaStoredOrPorts
