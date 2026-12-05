import Definitions.Def_Foundations_VerificationSignHistory

/-! # Stateful verification denial with a bounded native clock -/
namespace Foundations.VerificationDenyHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open VerificationReplay (W Signed)
open VerificationDenyTape (program history pair flags)
def clock (count cap : ℕ) := count*(2*(cap+count)+5)
noncomputable def handler (p : MAC.Params) (T N B C : ℕ) : Relay.FwdRoutine 6 1 :=
  fwdF (liftOps (ops' := 1) (XProg.prog (program p T N B)).compile) (clock (program p T N B).pcount C)
theorem law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (p : MAC.Params) (T N B C : ℕ) (q : W) (s : Signed)
    (hq : q.length≤T) (hs : s.length≤N) (hb : ∀ z ∈ s,(pair z).length<B)
    (hc : q.length≤C) (hl : (history s).length≤C) :
    Relay.FwdRuns O (handler p T N B C) (Inline.layout (m:=3) q [] (history s))
      (fun u => PMF.pure (Inline.layout q (if VerificationSelector.fresh p q s then encBit false else []) (history s),u)) := by
  let P := program p T N B
  let v := Inline.layout (m:=3) q [] (history s)
  have fits : Fits v (fun _ => C) := by intro i;fin_cases i <;> simp_all [v,Inline.layout]
  have ht := timeBoundT_le_pcount P (flags ..).1 (fun _ => C) (fun _ => le_refl C)
  have h := SRuns.lift (ops':=1) (srunsProg (.prog P) (ElGamalM.wf_of_lf _ (flags ..).1) (fun _ => C))
  have hh := h.mono (show XProg.timeBoundT (.prog P) (fun _ => C) ≤ clock P.pcount C from ht)
    (P' := fun x => x=v) (fun _ e => e ▸ fits)
  have z := fwdRuns_of_sruns O _ _ hh v rfl
  simpa [handler,v,P,XProg.compile,XProg.denote,denote_eq_run_of_coinFree _ (flags ..).2,
    VerificationDenyTape.law p T N B q s hq hs hb,ProbOracleComp.runWith_sample] using z
end Foundations.VerificationDenyHandler
