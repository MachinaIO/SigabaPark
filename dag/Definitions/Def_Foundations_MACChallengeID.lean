import Definitions.Def_Foundations_PasswordMoves
import Definitions.Def_Foundations_MAC

/-! # Challenge generation for Boneh–Shoup Theorem 18.6, p. 741

Both the shared key and the fresh challenge must appear twice in the ID machine's
encoded output. The verifier first replaces its entire input by a fixed parameter
tuple. This ignores even an arbitrarily long adversarial commitment.
-/ 
namespace Foundations.MACChallengeID
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM PasswordMoves

noncomputable def challenge (p : ID.Params) (n : ℕ) : Machine :=
  (wordMP (encodeTuple [ID.paramsWord p])).andThenLin (draw p n)

def drawCost (p : ID.Params) (n : ℕ) :=
  KM * (paramLen p + (8*((ID.paramsWord p).length+1)+2) + 3*n +
    (duplicate n).pcount + 3)^2

def challengeCost (p : ID.Params) (n : ℕ) :=
  500000 * ((KM + 6*3^42*65*241) * ((encodeTuple [ID.paramsWord p]).length+3)^2) * drawCost p n

theorem draw_cost (p : ID.Params) (n : ℕ) : (draw p n).cost ≤ drawCost p n := by
  simpa [draw,drawCost] using cost_parseCM_le [(1 : Fin 42)] n (dupShape n).1
    ((ID.paramsWord p).length+1) (paramLen p)

theorem challenge_cost (p : ID.Params) (n : ℕ) : (challenge p n).cost ≤ challengeCost p n := by
  exact (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_wordMP _)) (draw_cost ..))

theorem run_challenge (p : ID.Params) (n : ℕ) (x : List Bool) :
    (challenge p n).run x = (uniformWord n).map (fun c => encodeTuple [c,c]) := by
  rw [challenge,Machine.run_andThenLin,run_wordMP,PMF.pure_bind,run_draw]

end Foundations.MACChallengeID
