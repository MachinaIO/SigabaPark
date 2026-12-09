import Definitions.Def_Foundations_NoncePadCandidate
import Definitions.Def_Foundations_VerificationDenyHandler

/-! Clocked terminal port for the nonce-pad strong-forgery experiment. -/
namespace Foundations.NoncePadCandidatePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open NonceWordFilter (Signed W)
open NoncePadCandidate (program flags fresh history)
open NoncePadTerminal (packet)

noncomputable def routine (p : NonceMAC.Params) (T N B C : ℕ) : Relay.FwdRoutine 6 1 :=
  fwdF (liftOps (ops':=1) (XProg.prog (program p T N B)).compile)
    (VerificationDenyHandler.clock (program p T N B).pcount C)

theorem native {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : NonceMAC.Params) (T N B C : ℕ)
    (q : W) (s : Signed) (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z∈s,(packet z).length<B)
    (hc : q.length≤C) (hl : (history s).length≤C) :
    Relay.FwdRuns O (routine p T N B C) (Inline.layout (m:=3) q [] (history s))
      (fun u => PMF.pure (Inline.layout q (if fresh p q s then encBit false else []) (history s),u)) := by
  let P := program p T N B
  let x := Inline.layout (m:=3) q [] (history s)
  have fits : Fits x (fun _ => C) := by intro i;fin_cases i <;> simp_all [x,Inline.layout]
  have h := SRuns.lift (ops':=1) (srunsProg (.prog P) (wf_of_lf _ (flags ..).1) (fun _ => C))
  have hh := h.mono (show XProg.timeBoundT (.prog P) (fun _ => C)≤VerificationDenyHandler.clock P.pcount C from
    timeBoundT_le_pcount _ (flags ..).1 _ (fun _ => le_rfl)) (P':=fun y => y=x) (fun _ e => e ▸ fits)
  simpa [routine,P,x,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ (flags ..).2,
    NoncePadCandidate.law p T N B q s hq hs hb,ProbOracleComp.runWith_sample] using fwdRuns_of_sruns O _ _ hh x rfl

def pass (p : NonceMAC.Params) (T N B : ℕ) (q : W) (s : Signed) :=
  ((program p T N B).run (Inline.layout (m:=3) q [] (history s)) 1) != []

noncomputable def verdict (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W) (T N B : ℕ)
    (s : Signed) (q : W) := if pass p T N B q s then
    match decodeArgs 3 q with
    | some [m,t,v] => NonceMAC.accepts p I k m t v
    | _ => PMF.pure false
  else PMF.pure false

theorem game (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W) (T N B : ℕ)
    (s : Signed) (q : W) (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z∈s,(packet z).length<B) :
    verdict p I k T N B s q=NonceMAC.forgeryWins p I k s q := by
  have gate : pass p T N B q s=fresh p q s := by
    unfold pass
    rw [NoncePadCandidate.law p T N B q s hq hs hb]
    cases fresh p q s <;> rfl
  unfold verdict NonceMAC.forgeryWins
  rw [gate]
  unfold NoncePadCandidate.fresh
  cases eq : decodeArgs 3 q with
  | none => rfl
  | some xs =>
    rcases xs with _|⟨m,_|⟨t,_|⟨v,_|⟨z,zs⟩⟩⟩⟩ <;> try rfl
    simp only [decide_eq_true_eq]
end Foundations.NoncePadCandidatePort
