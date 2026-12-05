import Definitions.Def_Foundations_FDHReachableGame
import Definitions.Def_Foundations_TDF

/-! # Charging the native inverter in the actual TDF one-wayness game
The generated-key ROM forgery bound uses the TDF's own sampled key, preimage
and image and its actual adversary input convention. A local execution law
for the inverter at each runtime challenge suffices for this game bridge. -/
namespace Foundations.FDHTDFGameBridge
open SigabaNeo Cslib ROM FDHDynamicSlot FDHDynamicExtraction
open FDHNativeSigningJournal FDHNativeGeneratedGame FDHDynamicGame

theorem nativeGame (h : ROM.Params) (p : Signature.Params) (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig)
    (f inv : (Word × Word) → Word → Word) (A : Machine 2) (j : ℕ) (B : Machine)
    (sample : ∀ k∈(TDF.keyGen tp t).support,TDF.samp tp t k.1=uniformWord h.outLen)
    (eval : ∀ k∈(TDF.keyGen tp t).support,∀ x∈(uniformWord h.outLen).support,TDF.eval tp t k.1 x=PMF.pure (f k x))
    (invertible : ∀ k∈(TDF.keyGen tp t).support,Function.LeftInverse (inv k) (f k))
    (run : ∀ k∈(TDF.keyGen tp t).support,∀ x∈(uniformWord h.outLen).support,
      B.run (encodeTuple [TDF.paramsWord tp,k.1,f k x]) =
        (A.runWith (FDHDynamicSlot.host h (allowed p) (f k) (f k x))
          (encodeTuple [Signature.paramsWord p,k.1]) (.waiting j,empty)).map (fun r => candidate r.1)) :
    prob (histories h p A (TDF.keyGen tp t) f j) (inverts f)=TDF.owAdv tp t B := by
  classical
  let μ := histories h p A (TDF.keyGen tp t) f j
  have dist : TDF.powGame id tp t B = μ.map (fun r => (candidate r.2.2.1,r.2.1)) := by
    unfold TDF.powGame TDF.draw μ histories
    simp only [PMF.bind_bind,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    rw [sample k hk]
    apply Probability.PMF.bind_congr_on_support
    intro x hx
    rw [eval k hk x hx,PMF.pure_map,PMF.pure_bind]
    change (B.run (encodeTuple [TDF.paramsWord tp,k.1,f k x])).map _=_
    rw [run k hk x hx,PMF.map_comp,PMF.map_comp];rfl
  unfold TDF.owAdv TDF.powAdv
  rw [dist]
  unfold prob
  rw [PMF.toOuterMeasure_map_apply]
  apply congrArg ENNReal.toReal
  apply le_antisymm <;> apply PMF.toOuterMeasure_mono
  · rintro ⟨k,x,v⟩ ⟨hh,supp⟩
    have key : k∈(TDF.keyGen tp t).support := by
      simp only [μ,histories,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at supp
      obtain ⟨a,ha,_,_,_,_,eq⟩ := supp;cases eq;exact ha
    exact (invertible k key).injective hh
  · rintro ⟨k,x,v⟩ ⟨hh,_⟩
    exact congrArg (f k) hh

theorem security (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (tp : TDF.Params) (t : SigabaNeo.Impl TDF.sig) (f inv : (Word × Word) → Word → Word) (A : Machine 2)
    (gen : ROMSignature.keyGen h p i empty=(TDF.keyGen tp t).map (fun k => (k,empty)))
    (methods : ∀ k∈(TDF.keyGen tp t).support,FDHReachableGame.Signs h p i k.2 (inv k) ∧ FDHReachableGame.Verifies h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput)
    (sample : ∀ k∈(TDF.keyGen tp t).support,TDF.samp tp t k.1=uniformWord h.outLen)
    (eval : ∀ k∈(TDF.keyGen tp t).support,∀ x∈(uniformWord h.outLen).support,TDF.eval tp t k.1 x=PMF.pure (f k x))
    (B : Fin (A.time+1) → Machine)
    (run : ∀ j k,k∈(TDF.keyGen tp t).support → ∀ x∈(uniformWord h.outLen).support,
      (B j).run (encodeTuple [TDF.paramsWord tp,k.1,f k x]) =
        (A.runWith (FDHDynamicSlot.host h (allowed p) (f k) (f k x))
          (encodeTuple [Signature.paramsWord p,k.1]) (.waiting j,empty)).map (fun r => candidate r.1))
    (hard : TDF.OneWay tp t) :
    ∃ j,WinBits tp.secBits ((A.time+1)*(B j).cost) (prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p)) := by
  obtain ⟨j,hj⟩ := FDHReachableGame.loss h p i _ gen f inv methods room A
  rw [nativeGame h p tp t f inv A j (B j) sample eval (fun k hk => (methods k hk).2.2.2) (run j)] at hj
  refine ⟨j,?_⟩
  unfold WinBits
  push_cast
  calc
    _ ≤ (2:ℝ)^tp.secBits*((A.time+1:ℕ)*TDF.owAdv tp t (B j)) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = ((A.time:ℝ)+1)*((2:ℝ)^tp.secBits*TDF.owAdv tp t (B j)) := by push_cast;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hard _) (by positivity)
end Foundations.FDHTDFGameBridge
