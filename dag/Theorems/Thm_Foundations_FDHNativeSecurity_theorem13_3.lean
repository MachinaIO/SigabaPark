import Definitions.Def_Foundations_FDHNativeSecurity

open Foundations SigabaNeo Cslib ROM FDHSignatureImplementation FDHNativeSecurity

/-- For the native full-domain hash signature from a fixed-width trapdoor permutation, the explicit bounded-cache inverter loses a factor of at most the forger clock plus one, or the ceiling binary logarithm of that factor in security bits, at uniform total reduction cost. -/
theorem Foundations.FDHNativeSecurity.theorem13_3 : ∃ K d : ℕ,∀ (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params)
    (t : SigabaNeo.Impl TDF.sig) (D : FullDomain h tp t)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (hard : TDF.OneWay tp t) (A : Machine 2),
    let W := A.cost+(t.machine TDF.Alg.keyGen).cost+(t.machine TDF.Alg.eval).cost+
      (Signature.paramsWord p).length+(TDF.paramsWord tp).length+h.maxInput+h.outLen
    ∃ j : Fin (A.time+1),
      (FDHNativeInversion.machine ⟨h,p,tp,t,A,j⟩).cost≤K*(W+1)^d ∧
      prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p)≤
        (A.time+1 : ℕ)*TDF.owAdv tp t (FDHNativeInversion.machine ⟨h,p,tp,t,A,j⟩) ∧
      WinBits tp.secBits ((A.time+1)*(K*(W+1)^d))
        (prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p)) ∧
      (Nat.clog 2 (A.time+1) ≤ tp.secBits → WinBits (tp.secBits-Nat.clog 2 (A.time+1)) (K*(W+1)^d)
        (prob (ROMSignature.forgeExp h p (impl h p tp t) none A) (Signature.Wins p))) := by sorry
