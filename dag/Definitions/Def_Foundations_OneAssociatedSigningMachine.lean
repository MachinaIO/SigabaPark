import Definitions.Def_Foundations_OneAssociatedCaptureLaw
import Definitions.Def_Foundations_NonceTerminalCost

/-! One physical signing-channel adversary for a selected one-time CCA
trial. The closed terminal parser runs even when the source times out. -/
namespace Foundations.OneAssociatedSigningMachine
open SigabaNeo Cslib Turing OneAssociatedGame
open OneAssociatedSigningInline (host)
def replyLimit (E : Impl Cipher.sig) (lim : ℕ) := 2*((E.machine Cipher.Alg.enc).time+lim)+2
noncomputable def inner (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (A : Machine 2) (lim j : ℕ) :=
  (OneAssociatedSigningInline.machine (OneAssociatedFrozenDriver.machine A (replyLimit E lim) j) p E ke b lim).fixInput (publicWord p)
noncomputable def machine (p : Params) (E : Impl Cipher.sig) (ke : W) (b : Bool) (A : Machine 2) (lim j : ℕ) :=
  let F := OneAssociatedTotalCandidate.machine A.time
  let V := inner p E ke b A lim j
  NonceTerminalMachine.machine V (NonceTerminalRoutines.core V F).time lim F
theorem bound {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Params) (E : Impl Cipher.sig)
    (ke : W) (b : Bool) (lim : ℕ) (hl : ∀ q u z,z∈(O (0,q) u).support → z.1.length≤lim)
    (q : Fin 2 × W) (s : List W × σ) (z : W × List W × σ) (hz : z∈(host p E ke b O q s).support) :
    z.1.length≤replyLimit E lim := by
  unfold host at hz;split at hz
  · split at hz
    · rw [PMF.mem_support_pure_iff] at hz;subst z;simp
    · obtain ⟨c,hc,hr⟩ := (PMF.mem_support_bind_iff ..).mp hz
      obtain ⟨a,ha,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      have h₁ := ElGamalR.length_enc_le _ _ _ _ _ hc
      have h₂ := hl _ _ _ ha
      simp [PRFMAC.length_two,replyLimit,ElGamalR.TE] at *;omega
  · rw [PMF.mem_support_pure_iff] at hz;subst z
    unfold OneAssociatedSemantic.deny;split <;> first | exact Nat.zero_le _ | (split <;> simp [replyLimit])
theorem run {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : Params) (E : Impl Cipher.sig)
    (ke : W) (b : Bool) (A : Machine 2) (lim j : ℕ) (hl : ∀ q u z,z∈(O (0,q) u).support → z.1.length≤lim)
    (input : W) (u : σ) :
    (machine p E ke b A lim j).runWith O input u =
      ProbOracleComp.runWith O (OneAssociatedStop.select p E ke b (A.machine.runOracle A.time (publicWord p)) [] j) u := by
  let V := inner p E ke b A lim j
  let F := OneAssociatedTotalCandidate.machine A.time
  rw [machine,NonceTerminalMachine.run _ _ _ _ le_rfl O hl,inner,Machine.runWith_fixInput,
    OneAssociatedSigningInline.faithful O _ p E ke b lim hl,OneAssociatedFrozenDriver.law _ A _ j (bound O p E ke b lim hl)]
  rw [PMF.map_comp,PMF.bind_map]
  have eq := OneAssociatedCaptureLaw.equivalent p E ke b O A.time (A.machine.runOracle A.time (publicWord p))
    (MultiTapePTM.query_bounds_runOracle ..).2 [] j u
  rw [←eq,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  simp only [Function.comp_def,OneAssociatedTotalCandidate.law _ _ (List.length_take_le ..),PMF.pure_map]
  rfl
end Foundations.OneAssociatedSigningMachine
