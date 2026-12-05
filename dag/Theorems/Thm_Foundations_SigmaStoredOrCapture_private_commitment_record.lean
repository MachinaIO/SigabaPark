import Definitions.Def_Foundations_SigmaStoredOrCapture

namespace Foundations.SigmaStoredOrCapture
open SigabaNeo Cslib IDHostCircuit
open SigmaOrRawFields (domain)

theorem private_commitment_record (N : ℕ) (q base old r : Wd) (fit : (encodeTuple [encodeTuple [q,encodeTuple [base,old]],r]).length≤N) :
    (post.gate N).M.run (encodeTuple [encodeTuple [q,encodeTuple [base,old]],r])=
      PMF.pure (encodeTuple [r,encodeTuple [base,if r=[] then old else q]]) := by
  apply Foundations.SigmaStoredOrCapture.record <;> assumption

end Foundations.SigmaStoredOrCapture
