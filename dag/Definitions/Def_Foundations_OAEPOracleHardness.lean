import Definitions.Def_Foundations_HybridROMNative
import Definitions.Def_Foundations_OAEPGuardedGame
/-! # Removing the independent random oracle from a partial inverter
The reduction is a native, oracle-free family on the same trapdoor
instance. Its initial cache is empty and it retains the attacker's output.
The polynomial bound controls description size as well as runtime. -/
namespace Foundations.OAEPOracleHardness
open SigabaNeo Cslib ROM MerkleBounds
open scoped NNReal
noncomputable def partialAdv (h : ROM.Params) (f : Word → Word) (p : TDF.Params)
    (I : SigabaNeo.Impl TDF.sig) (A : Machine 1) :=
  prob ((TDF.draw p I).bind fun t =>
    (A.runWith (fun q => ROM.hash h true q.2) (TDF.view p t) empty).map
      (fun r => (r.1,f t.x))) fun v => v.1=v.2

theorem exact_law (h : ROM.Params) (f : Word → Word) (p : TDF.Params)
    (I : SigabaNeo.Impl TDF.sig) (A : Machine 1) :
    TDF.powAdv f p I (HybridROMNative.machine h A)=partialAdv h f p I A := by
  simp only [TDF.powAdv,TDF.powGame,HybridROMNative.law,PMF.map_comp,partialAdv,Function.comp_def]

theorem poly_cost (h : ℕ → ROM.Params) (A : ℕ → Machine 1)
    (hh : OAEPGuardedGame.poly (fun n => (h n).maxInput+(h n).outLen))
    (ha : OAEPGuardedGame.poly (fun n => (A n).cost)) :
    OAEPGuardedGame.poly (fun n => (HybridROMNative.machine (h n) (A n)).cost) := by
  obtain ⟨K,d,b⟩ := HybridROMNative.uniform
  have base : Poly id (fun n => (h n).maxInput+(h n).outLen+(A n).cost+1) :=
    ((Poly.add (z:=id) hh ha).add (MerkleBounds.const 1))
  exact ((MerkleBounds.const K).mul (base.pow d)).of_le (fun n => b (h n) (A n))

/-- Independent public hashing preserves the partial-OW premise of the
guarded OAEP theorem, even for adaptively queried inverters. -/
theorem from_partialHard (f : ℕ → OAEPGuardedGame.Format) (T : ℕ → OAEPGuardedGame.Trapdoor)
    (hard : OAEPGuardedGame.partialHard f T) (h : ℕ → ROM.Params)
    (hh : OAEPGuardedGame.poly (fun n => (h n).maxInput+(h n).outLen))
    (A : ℕ → Machine 1) (ha : OAEPGuardedGame.poly (fun n => (A n).cost)) :
    Crypto.Negligible (fun n => Real.toNNReal (partialAdv (h n) (List.drop (8+(f n).h))
      (T n).t (T n).impl (A n))) := by
  simpa only [exact_law] using hard _ (poly_cost h A hh ha)
end Foundations.OAEPOracleHardness
