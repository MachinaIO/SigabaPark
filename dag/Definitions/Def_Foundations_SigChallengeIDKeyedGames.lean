import Definitions.Def_Foundations_SigChallengeIDSession

/-! # Key initialization for the two active identification reductions

Boneh–Shoup Theorems 18.6 and 18.7. The adversary receives exactly the input
of the concrete ID game, including the public verification key in the
signature case. The law is joint in its output and the final session state.
-/
namespace Foundations.SigChallengeIDKeyedGames
open SigabaNeo SigChallengeID SigChallengeIDGuard SigChallengeIDActiveCalls SigChallengeIDSession Cslib

theorem mac_keys (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ) :
    ID.gen p (mac p q J n) = (uniformWord q.keyLen).map (fun w => (w,w)) := by
  change (((PasswordMoves.draw p q.keyLen).run _).map _ |>.map _) = _
  rw [PasswordMoves.run_draw, PMF.map_comp, PMF.map_comp]
  congr 1; funext w
  change ((decodeTuple 2 (encodeTuple [w,w])).getD 0 [],(decodeTuple 2 (encodeTuple [w,w])).getD 1 []) = _
  rw [show 2=[w,w].length from rfl,decodeTuple_encodeTuple]; rfl

theorem sig_keys (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ) :
    ID.gen p (signature p q J n) = Signature.keyGen q J := by
  change (((GlueP.wordMP _ |>.andThenLin (J.machine Signature.Alg.keyGen)).run _).map _ |>.map _) = _
  rw [Machine.run_andThenLin,GlueP.run_wordMP,PMF.pure_bind];rfl

theorem mac_game (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n : ℕ)
    (A : Machine ID.Attack.weakActive.channels.length) :
    let B := cap p (MAC.paramsWord q) n q.keyLen (J.machine MAC.Alg.sign).time
    ID.exp p (mac p q J n) ID.Attack.weakActive A =
      (uniformWord q.keyLen).bind fun k => simulate ID.Attack.weakActive n (fun c => MAC.sign q J k c)
        (fun c z => if (encodeTuple [ID.paramsWord p,k,c,z]).length≤B then MAC.verify q J k c z
          else PMF.pure []) A (encodeTuple [ID.paramsWord p,[]]) := by
  intro B
  unfold ID.exp
  rw [mac_keys,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have h := (BitString.length_of_mem_support_uniformList hk).le
  simp only [MAC.sign,MAC.verify,Glue.out1_eq_map J MAC.Alg.sign rfl,Glue.out1_eq_map J MAC.Alg.verify rfl]
  exact simulation p (MAC.paramsWord q) n q.keyLen (PasswordMoves.draw p q.keyLen)
    (J.machine MAC.Alg.sign) (J.machine MAC.Alg.verify) (J.deterministic _ rfl)
    ID.Attack.weakActive rfl k k h h A _

theorem sig_game (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n : ℕ)
    (A : Machine ID.Attack.active.channels.length) :
    let keys := (J.machine Signature.Alg.keyGen).time
    let B := cap p (Signature.paramsWord q) n keys (J.machine Signature.Alg.sign).time
    ID.exp p (signature p q J n) ID.Attack.active A =
      (Signature.keyGen q J).bind fun k => simulate ID.Attack.active n (fun c => Signature.sign q J k.2 c)
        (fun c z => if (encodeTuple [ID.paramsWord p,k.1,c,z]).length≤B then Signature.verify q J k.1 c z
          else PMF.pure []) A (encodeTuple [ID.paramsWord p,k.1]) := by
  intro keys B
  unfold ID.exp
  rw [sig_keys]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have h := sig_sizes q J k hk
  simp only [Signature.sign,Signature.verify,Glue.out1_eq_map J Signature.Alg.sign rfl,Glue.out1_eq_map J Signature.Alg.verify rfl]
  exact simulation p (Signature.paramsWord q) n keys
    ((GlueP.wordMP (encodeTuple [Signature.paramsWord q])).andThenLin (J.machine Signature.Alg.keyGen))
    (J.machine Signature.Alg.sign) (J.machine Signature.Alg.verify) (J.deterministic _ rfl)
    ID.Attack.active rfl k.1 k.2 h.2 h.1 A _

end Foundations.SigChallengeIDKeyedGames
