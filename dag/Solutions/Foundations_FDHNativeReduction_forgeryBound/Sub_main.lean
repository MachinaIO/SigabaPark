import Definitions.Def_Foundations_FDHNativeReduction

open Foundations SigabaNeo Cslib ROM FDHNativeInversion FDHReachableGame FDHNativeReduction

/-- In the random oracle model the generated-key signature game is bounded by the adversary clock plus one times the actual TDP one-wayness advantage of a fully compiled bounded-cache inverter under the reachable method laws. -/
theorem solution (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (f inv : (Word × Word) → Word → Word) (A : Machine 2)
    (gen : ROMSignature.keyGen h p i empty=(TDF.keyGen tp t).map (fun k => (k,empty)))
    (methods : ∀ k∈(TDF.keyGen tp t).support,Signs h p i k.2 (inv k) ∧ Verifies h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput)
    (sample : ∀ k∈(TDF.keyGen tp t).support,TDF.samp tp t k.1=uniformWord h.outLen)
    (eval : ∀ k∈(TDF.keyGen tp t).support,∀ x∈(uniformWord h.outLen).support,TDF.eval tp t k.1 x=PMF.pure (f k x)) :
    ∃ j : Fin (A.time+1),prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ)*TDF.owAdv tp t (machine ⟨h,p,tp,t,A,j⟩) := by
  exact FDHNativeReduction.reduction h p i tp t f inv A gen methods room sample eval
