import Definitions.Def_Foundations_MACChallengeID
import Definitions.Def_Foundations_Signature

/-! # Authentication calls in challenge–response identification

Boneh–Shoup v0.6, Theorems 18.6–18.7, pp. 741–742. An ID response has an
extra prover-state argument. The routing program removes it, rewrites the primitive
parameters, and invokes the original signing machine. Verification retains all
three arguments. The verifier's state is the original challenge.
-/
namespace Foundations.SigChallengeID
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM PasswordMoves
open Turing MultiTapeTM
abbrev Word := List Bool

def fields (verify : Bool) : List (Fin 42) := if verify then [5,2,3,4] else [5,2,4]

def routerP (verify : Bool) (pw : Word) (N : ℕ) : Prog 42 :=
  putW 5 pw ⨾ frmL 41 N (fields verify)

theorem flags (v : Bool) (pw : Word) (N : ℕ) :
    (routerP v pw N).LoopFree ∧ (routerP v pw N).CoinFree :=
  ⟨⟨loopFree_putW ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (cf_frmL ..)⟩

noncomputable def router (v : Bool) (pw : Word) (N : ℕ) :=
  parseM [1,2,3,4] (routerP v pw N) (N+1) (8*N+4)

theorem router_run (v : Bool) (pw a k c z : Word) (N : ℕ)
    (ha : a.length ≤ N) (hk : k.length ≤ N) (hc : c.length ≤ N)
    (hz : z.length ≤ N) (hp : pw.length ≤ N) :
    (router v pw N).run (encodeTuple [a,k,c,z]) =
    PMF.pure (encodeTuple (if v then [pw,k,c,z] else [pw,k,z])) := by
  rw [router,run_parseM _ (by unfold Reserved; decide) _ (flags ..).1 (flags ..).2 _ _ _ rfl
    (by intro w hw; simp at hw; rcases hw with rfl|rfl|rfl|rfl <;> omega)
    (by simp [encodeTuple_cons,encodeTuple_nil];omega)]
  cases v <;> rw [routerP,run_seq,run_putW] <;>
    rw [run_frmL _ _ _ _ (by decide) (by decide) (by
      intro i hi; simp [fields] at hi; rcases hi with h|h|h <;> first
        | subst i; simp [ld,updApp]; assumption
        | rcases h with rfl|rfl <;> simp [ld,updApp] <;> assumption)] <;> rfl

noncomputable def call (v : Bool) (pw : Word) (N : ℕ) (M : Machine) :=
  (router v pw N).andThenLin M

theorem call_run (v : Bool) (pw a k c z : Word) (N : ℕ) (M : Machine)
    (ha : a.length ≤ N) (hk : k.length ≤ N) (hc : c.length ≤ N)
    (hz : z.length ≤ N) (hp : pw.length ≤ N) :
    (call v pw N M).run (encodeTuple [a,k,c,z]) =
    M.run (encodeTuple (if v then [pw,k,c,z] else [pw,k,z])) := by
  rw [call,Machine.run_andThenLin,router_run _ _ _ _ _ _ _ ha hk hc hz hp,PMF.pure_bind]

theorem det_call (v : Bool) (pw : Word) (N : ℕ) (M : Machine) (hm : M.Deterministic) :
    (call v pw N M).Deterministic := by
  apply Carry.deterministic_andThenLin _ _ _ hm
  apply Kit.deterministic_machineC
  change (parseP _ _ _).CoinFree
  exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(flags ..).2⟩

def routeCost (v : Bool) (pw : Word) (N : ℕ) :=
  KM*(8*N+4+4*(8*(N+1)+2)+(routerP v pw N).pcount+2)^2

theorem call_cost (v : Bool) (pw : Word) (N : ℕ) (M : Machine) :
    (call v pw N M).cost ≤ 500000 * routeCost v pw N * M.cost := by
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  simpa [router,routeCost] using cost_parseM_le ([1,2,3,4] : List (Fin 42)) (flags v pw N).1 (N+1) (8*N+4)

noncomputable def implementation (p : ID.Params) (n N : ℕ) (pw : Word)
    (G S V : Machine) (hv : V.Deterministic) : Impl ID.sig where
  machine a :=
    if a = ID.Alg.gen then G
    else if a = ID.Alg.prove1 then wordMP (encodeTuple [[],[]])
    else if a = ID.Alg.verify1 then MACChallengeID.challenge p n
    else if a = ID.Alg.prove2 then call false pw N S
    else call true pw N V
  deterministic a ha := by fin_cases a <;> first | contradiction | exact det_call _ _ _ _ hv

noncomputable def symmetric (p : ID.Params) (q : MAC.Params) (J : Impl MAC.sig) (n N : ℕ) :=
  implementation p n N (MAC.paramsWord q) (draw p q.keyLen) (J.machine MAC.Alg.sign)
    (J.machine MAC.Alg.verify) (J.deterministic _ rfl)

noncomputable def asymmetric (p : ID.Params) (q : Signature.Params) (J : Impl Signature.sig) (n N : ℕ) :=
  implementation p n N (Signature.paramsWord q)
    ((wordMP (encodeTuple [Signature.paramsWord q])).andThenLin (J.machine Signature.Alg.keyGen))
    (J.machine Signature.Alg.sign) (J.machine Signature.Alg.verify) (J.deterministic _ rfl)

end Foundations.SigChallengeID
