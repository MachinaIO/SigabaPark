import Definitions.Def_Foundations_FDHDynamicExtraction

/-! # Adaptive ROM forgery bounded by inversion on the runtime key and image
The inverter returns the candidate signature already emitted by the original
two-port machine. It never invokes the trapdoor, or the final signature
verification procedure. The cost in query guesses is exactly the clock plus one. -/
namespace Foundations.FDHDynamicGame
open SigabaNeo Cslib ROM FDHDynamicSlot FDHDynamicExtraction FDHAdaptiveVerification
open FDHNativeSigningJournal FDHNativeGeneratedGame

noncomputable def histories (h : ROM.Params) (p : Signature.Params) (A : Machine 2) (kg : PMF (Word × Word))
    (f : (Word × Word) → Word → Word) (j : ℕ) :=
  kg.bind fun k => (uniformWord h.outLen).bind fun x =>
    (A.runWith (FDHDynamicSlot.host h (allowed p) (f k) (f k x))
      (encodeTuple [Signature.paramsWord p,k.1]) (.waiting j,empty)).map (fun r => (k,x,r))
noncomputable def inverts (f : (Word × Word) → Word → Word) (v : (Word × Word) × Word × Word × FDHDynamicSlot.Store) :=
  f v.1 (candidate v.2.2.1)=f v.1 v.2.1

theorem loss (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (kg : PMF (Word × Word)) (gen : ROMSignature.keyGen h p i empty=kg.map (fun k => (k,empty)))
    (f inv : (Word × Word) → Word → Word)
    (methods : ∀ k∈kg.support,Signing h p i k.2 (inv k) ∧ Verification h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) :
    ∃ j : Fin (A.time+1),prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ)*prob (histories h p A kg f j) (inverts f) := by
  obtain ⟨j,hj⟩ := FDHNativeGeneratedGame.loss h p i kg gen f inv methods room A
  refine ⟨j,hj.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  let tail := fun (v : (Word × Word) × Word × Word × FDHDynamicSlot.Store) =>
    (ProbOracleComp.runWith (FDHDynamicSlot.host h (allowed p) (f v.1) (f v.1 v.2.1))
      (finish h (allowed p) (f v.1) v.2.2.1) v.2.2.2).map (score accepted)
  have eq : (kg.bind (fun k => (uniformWord h.outLen).bind fun x =>
      FDHAdaptiveGuess.atSlot h (allowed p) (f k) accepted (some (f k x))
        (verified h (allowed p) (f k) A (encodeTuple [Signature.paramsWord p,k.1])) j empty)) =
      (histories h p A kg f j).bind tail := by
    simp only [histories,PMF.bind_bind,PMF.bind_map,Function.comp_apply,←replay,verified,
      ProbOracleComp.runWith_bind,PMF.map_bind,tail]
    rfl
  rw [eq]
  apply HashSign.prob_bind_le
  rintro ⟨k,x,r⟩ hr b hb rfl
  simp only [histories,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
  obtain ⟨k',_,x',_,r',hr',eq⟩ := hr
  cases eq
  obtain ⟨z,hz,win⟩ := (PMF.mem_support_map_iff ..).mp hb
  apply output h (allowed p) (f k) (f k x) r.1 r.2 _ z hz win
  exact ProbOracleComp.runWith_invariant _ Good (fun q s hs a t ht => keep h _ _ _ q s hs (a,t) ht)
    (A.machine.runOracle A.time _) (.waiting j,empty) (by simp [Good]) r.1 r.2 hr'
end Foundations.FDHDynamicGame
