import Definitions.Def_Foundations_Impl_Winternitz
import Definitions.Def_Foundations_PRFMAC_Machines

/-!
# Arbitrary message predicates in Winternitz encodings

With iteration count one, first append the message to a single bit computed by
an arbitrary predicate and then apply the usual binary checksum encoding. Range
and domination freedom hold for every predicate. On the all-zero secret key,
one application of bitwise complement reveals the predicate in the first
signature element. Thus a complexity bound for implementing all admissible
encodings must account for the cost of evaluating the encoding.
-/

namespace Foundations.WinternitzEncodingCost

open SigabaNeo Foundations.Winternitz

/-- The first digit is the arbitrary bit, followed by message and checksum digits. -/
def tagged (v : ℕ) (h : List Bool → Bool) (m : List Bool) : List ℕ :=
  encode 1 (v+1) (v+1) (h m :: m)

theorem tagged_range (v : ℕ) (h : List Bool → Bool) :
    IntoRange v 1 ((v+1)+(v+1)) (tagged v h) := by
  intro m hm
  exact intoRange_encode (v+1) 1 (v+1) (v+1) _ (by simp [hm])

theorem tagged_free (v : ℕ) (h : List Bool → Bool) : DominationFree v (tagged v h) := by
  intro m m' hm hm' hne
  apply dominationFree_encode (v := v+1) (d := 1) (n₀ := v+1) (n₁ := v+1)
    (by norm_num) (by simpa using Nat.lt_two_pow_self (n := v+1)) _ _
    (by simp [hm]) (by simp [hm'])
  exact fun e => hne (List.cons.inj e).2

theorem first_digit (v : ℕ) (h : List Bool → Bool) (m : List Bool) :
    (tagged v h m).getD 0 0 = (h m).toNat := by
  rw [tagged, getD_encode_lt _ (Nat.zero_lt_succ v)]
  cases hb : h m <;> simp [digit, bitsVal]

/-- The word-level signing law discloses the predicate for all exact-length messages. -/
theorem observed_bit (v : ℕ) (h : List Bool → Bool) (m : List Bool) :
    (sigVals (List.map Bool.not) (List.replicate ((v+1)+(v+1)) [false])
      (tagged v h m)).getD 0 [] = [h m] := by
  rw [getD_sigVals _ _ (by simp [tagged, length_encode]), first_digit]
  cases hb : h m <;> simp

theorem sign_discloses (p : Params) (h : List Bool → Bool) (impl : Impl Signature.sig)
    (hn : p.len = 1) (hc : p.chains = (p.msgLen+1)+(p.msgLen+1))
    (hL : IsWinternitzN p (tagged p.msgLen h) (List.map Bool.not) impl)
    (m : List Bool) (hm : m.length = p.msgLen) :
    (Signature.sign (sigParams p) impl (encodeTuple (List.replicate p.chains [false])) m).map
      (fun z => (Glue.decL z).getD 0 []) = PMF.pure [h m] := by
  rw [hL.2.1 _ (by simp) (by intro x hx; rw [(List.mem_replicate.mp hx).2, hn]; rfl) _ hm,
    PMF.pure_map]
  simp only [Glue.decL_encodeTuple, hc, observed_bit]

end Foundations.WinternitzEncodingCost
