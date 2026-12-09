import Definitions.Def_Foundations_MerkleOnlineGame
import Definitions.Def_Foundations_MerkleNativeForgeryGame
/-! # End-to-end forgery bound for the online Merkle challenger
The pool is independently sampled, the client chooses its paths adaptively,
and its transcript is sent to the fixed terminal extraction machine. -/
namespace Foundations.MerkleOnlineForgery
open SigabaNeo Cslib Cslib.Probability.PMF MerkleTreeOracle MerkleSlotSimulation
open MerkleSlotExperiment MerkleSlotKeys MerkleIndexedForger MerkleSlotExtraction
abbrev W := List Bool
noncomputable def game {Coins : Type} [Fintype Coins] [Nonempty Coins] (gen : Coins → W × W) (fallback : W × W)
    {N : ℕ} (g : Fin N) (serial : W → W) (sign : W → W → W → W) (S : Machine) (A : Attacker W W W W) :=
  (uniformOfFintype Coins).bind fun coin => (uniformOfFintype (Fin N → Coins)).bind fun t =>
    let keys:=pool gen fallback t
    let pk:=(gen coin).1
    let pub:=fun j:ℕ=>if j=g.val then pk else (keys j).1
    (ProbOracleComp.runWith (MerkleOnlineGame.oracle keys pk g.val serial S (host sign (gen coin).2))
      (record (A (pub 0)) []) (MerkleOnlineGame.store keys pk g [] ,())).map fun r=>view pub (r.1,[])
theorem same {Coins : Type} [Fintype Coins] [Nonempty Coins] (gen : Coins → W × W) (fallback : W × W)
    {N : ℕ} (g : Fin N) (serial : W → W) (sign : W → W → W → W) (S : Machine)
    (law : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w)) (A : Attacker W W W W) :
    game gen fallback g serial sign S A=planted gen fallback g serial sign A := by
  unfold game planted
  apply congrArg (PMF.bind _);funext coin
  apply congrArg (PMF.bind _);funext t
  dsimp only
  rw [execution,←MerkleOnlineGame.adaptive _ _ _ _ _ _ S law,PMF.map_comp]
  rfl

theorem reduction {Coins : Type} [Fintype Coins] [Nonempty Coins] (gen : Coins → W × W) (fallback : W × W)
    (b : MerkleNativeForgeryGame.Budget) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (sign : W → W → W → W)
    (S : Machine) (law : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    (verify : MerkleNativeForgeryGame.Verify) (A : Attacker W W W W)
    (fit : ∀ v∈(honestViews gen fallback (Q*d) id sign A).support,good id verify d Q v → MerkleNativeForgeryGame.Fits b v) :
    ((honestViews gen fallback (Q*d) id sign A).map (test (good id verify d Q))) true ≤
      (Q*d:ℕ)*(((uniformOfFintype (Fin (Q*d))).bind fun g =>
        (game gen fallback g id sign S A).bind fun v=>MerkleNativeForgeryGame.trial b d verify v g.val) true) := by
  simp only [same gen fallback _ id sign S law A]
  exact MerkleNativeForgeryGame.adaptive gen fallback b d Q hd sign verify A fit
end Foundations.MerkleOnlineForgery
