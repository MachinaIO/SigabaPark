import Definitions.Def_Foundations_MerkleIssuePort

open Foundations Foundations.MerkleIssuePort SigabaNeo Cslib

theorem solution {U : Type} (O : Fin 1 × (List Bool) → StateT U PMF (List Bool)) (Q L S : ℕ) (tag : Bool) (req cert st : (List Bool))
    (hr : req.length≤Q) (hc : cert.length≤Q) (hs : st.length≤S) :
    Relay.FwdRuns O (port Q L S) (Inline.layout (packet tag req cert) [] st) (fun u =>
      if tag then (O (0,req) u).map fun r => (Inline.layout (packet tag req cert) (r.1.take L) st,r.2)
      else PMF.pure (Inline.layout (packet tag req cert) cert st,u)) := by
  exact Foundations.MerkleIssuePort.sign O Q L S tag req cert st hr hc hs
