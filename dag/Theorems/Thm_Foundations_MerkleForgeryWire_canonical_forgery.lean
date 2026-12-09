import Definitions.Def_Foundations_MerkleForgeryWire

open Foundations Foundations.MerkleForgeryWire SigabaNeo

theorem Foundations.MerkleForgeryWire.canonical_forgery (B : ℕ) (m r a : W) (hw : (encodeTuple [m,encodeTuple [r,a]]).length≤B) :
    candidate B (encodeTuple [m,encodeTuple [r,a]])=encodeTuple [encodeTuple [m,r],a] := by
  sorry
