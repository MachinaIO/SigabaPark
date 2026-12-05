import Definitions.Def_Foundations_FDHNativeInversionCost
/-! # The explicit native reduction for ROM full-domain hash
The same installed TDP client and two-port host run on every generated key
and inversion challenge. The guessing charge is the client clock plus one;
the polynomial overhead is uniform in the machines and public parameters. -/
namespace Foundations.FDHNativeReduction
open SigabaNeo Cslib ROM FDHNativeInversion FDHReachableGame
theorem reduction (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (f inv : (Word × Word) → Word → Word) (A : Machine 2)
    (gen : ROMSignature.keyGen h p i empty=(TDF.keyGen tp t).map (fun k => (k,empty)))
    (methods : ∀ k∈(TDF.keyGen tp t).support,Signs h p i k.2 (inv k) ∧ Verifies h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput)
    (sample : ∀ k∈(TDF.keyGen tp t).support,TDF.samp tp t k.1=uniformWord h.outLen)
    (eval : ∀ k∈(TDF.keyGen tp t).support,∀ x∈(uniformWord h.outLen).support,TDF.eval tp t k.1 x=PMF.pure (f k x)) :
    ∃ j : Fin (A.time+1),prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ)*TDF.owAdv tp t (machine ⟨h,p,tp,t,A,j⟩) := by
  obtain ⟨j,b⟩ := FDHReachableGame.loss h p i _ gen f inv methods room A
  refine ⟨j,?_⟩
  apply b.trans_eq
  apply congrArg (fun x : ℝ => (A.time+1 : ℕ)*x)
  apply FDHTDFGameBridge.nativeGame h p tp t f inv A j _ sample eval (fun k hk => (methods k hk).2.2.2)
  intro k hk x hx
  have mem : f k x∈(uniformWord h.outLen).support := by
    rw [←(methods k hk).2.2.1]
    exact (PMF.mem_support_map_iff ..).mpr ⟨x,hx,rfl⟩
  exact FDHNativeInversion.run ⟨h,p,tp,t,A,j⟩ k hk (f k x)
    (BitString.length_of_mem_support_uniformList mem).le (f k)
    (fun z hz => eval k hk z (BitString.mem_support_uniformList_iff.mpr hz))
end Foundations.FDHNativeReduction
