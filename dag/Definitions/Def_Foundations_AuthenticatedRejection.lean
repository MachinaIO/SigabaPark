import Definitions.Def_Foundations_AE
import Definitions.Def_Foundations_CramerShoup_Kit

/-! Boneh–Shoup v0.6, Theorem 9.1, pp. 363–365, first game hop.
The rejection experiment records whether a fresh valid decryption was requested.
It answers that request with the reject word; replays retain the original empty
answer. The state flag is hidden from the machine. -/

namespace Foundations.AuthenticatedRejection
open SigabaNeo

abbrev History := List (List Bool)

def validReply (q : Fin 2 × List Bool) (w : List Bool) : Bool :=
  decide (q.1 ≠ 0) && (w.head? == some true)

/-- The real or rejecting reply, and the monotone event that separates them. -/
def mark (reject flag : Bool) (q : Fin 2 × List Bool) (x : List Bool × History) :
    List Bool × (History × Bool) :=
  (if reject && validReply q x.1 then [false] else x.1, x.2, flag || validReply q x.1)

noncomputable def oracle (p : Cipher.Params) (impl : Impl AE.sig) (one b reject : Bool)
    (k : List Bool) (q : Fin 2 × List Bool) (s : History × Bool) :=
  (AE.ccaOracle p impl one b k q s.1).map (mark reject s.2 q)

noncomputable def game (p : Cipher.Params) (impl : Impl AE.sig) (one b reject : Bool)
    (A : Machine 2) :=
  (uniformWord p.keyLen).bind fun k =>
    A.runWith (oracle p impl one b reject k) (Cipher.paramsWord p) ([], false)

theorem mono (p : Cipher.Params) (impl : Impl AE.sig) (one b reject : Bool) (k : List Bool)
    (q : Fin 2 × List Bool) (s : History) :
    ∀ y ∈ (oracle p impl one b reject k q (s, true)).support, y.2.2 = true := by
  intro y hy
  unfold oracle at hy
  rw [PMF.support_map] at hy
  obtain ⟨x, _, rfl⟩ := hy
  simp [mark]

theorem agree (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (k : List Bool)
    (q : Fin 2 × List Bool) (s : History) (y : List Bool × (History × Bool))
    (hy : y.2.2 = false) :
    oracle p impl one b false k q (s,false) y = oracle p impl one b true k q (s,false) y := by
  classical
  simp only [oracle, PMF.map_apply]
  apply tsum_congr
  intro x
  cases hv : validReply q x.1 with
  | false => simp [mark, hv]
  | true =>
    have hn (r : Bool) : y ≠ mark r false q x := by
      intro e
      rw [e] at hy
      simp [mark, hv] at hy
    simp [hn]

theorem project (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2) :
    (game p impl one b false A).map (fun y => (y.1, y.2.1)) = AE.ccaExp p impl one b A := by
  rw [game, PMF.map_bind, AE.ccaExp]
  apply congrArg _
  funext k
  apply CSKit.runWith_forget
  intro q s f
  simp [oracle, PMF.map_comp, Function.comp_def, mark]
  exact PMF.map_id _

theorem hop (p : Cipher.Params) (impl : Impl AE.sig) (one b : Bool) (A : Machine 2) :
    |outputsOne (AE.ccaExp p impl one b A) - outputsOne (game p impl one b true A)| ≤
      prob (game p impl one b true A) (fun y => y.2.2 = true) := by
  rw [← project, outputsOne, prob, PMF.toOuterMeasure_map_apply]
  apply CSKit.close_of_agree
  intro y hy
  have hz : y.2.2 = false := by simpa using hy
  unfold game
  rw [PMF.bind_apply, PMF.bind_apply]
  apply tsum_congr
  intro k
  rw [Machine.runWith, Machine.runWith]
  rw [CSKit.runWith_until_bad _ _ (mono p impl one b false k) (mono p impl one b true k)
    (agree p impl one b k) _ _ y hz]

end Foundations.AuthenticatedRejection
