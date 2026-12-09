import Definitions.Def_Foundations_Pairing
import Definitions.Def_Foundations_Pairing_Curves

/-!
# Bilinearity-gated pairing assumptions

The parameter of each assumption carries the arithmetic check and the full
pairing law on its designated subgroups. The certificate is erased when
computing the security estimate. All six challenger distributions retain the
original word encoding and sampling laws. A direct proof of the pairing law,
or exhaustive checking at small parameters, permits admission.
-/

namespace Foundations.Pairing.Certified
open SigabaNeo

abbrev Params := {P : Pairing.Params // P.check = true ∧ P.Bilinear}
abbrev PowerParams := {X : Estimate.PowerParams // X.grp.check = true ∧ X.grp.Bilinear}

def ofProof (P : Pairing.Params) (hc : P.check = true) (hb : P.Bilinear) : Params :=
  ⟨P,hc,hb⟩

def power (P : Params) (d : ℕ) (fs : List ℕ) : PowerParams :=
  ⟨⟨P.val,d,fs⟩,P.property⟩

/-- The exact finite decision procedure costs q² pairing tests in the worst case. -/
def bilinearCheck (P : Pairing.Params) : Bool :=
  decide (∀ a b : Fin P.q,
    P.pair (P.curve.smul a.val P.curve.gen) (P.smul2 b.val P.gen2) =
      P.pow P.gtGen (a.val*b.val))

theorem bilinearCheck_iff (P : Pairing.Params) : bilinearCheck P = true ↔ P.Bilinear := by
  simp [bilinearCheck, Pairing.Params.Bilinear]

def admit (P : Pairing.Params) : Option Params :=
  if h : P.check = true ∧ bilinearCheck P = true then
    some (ofProof P h.1 ((bilinearCheck_iff P).mp h.2))
  else none

theorem admit_eq_none_of_not_bilinear {P : Pairing.Params} (h : ¬ P.Bilinear) :
    admit P = none := by simp [admit,bilinearCheck_iff,h]

/-- A total computable estimate for callers that cannot carry a proof. -/
def rawH (P : Pairing.Params) : ℕ :=
  if bilinearCheck P then Estimate.H P else 0

theorem rawH_of_not_bilinear {P : Pairing.Params} (h : ¬ P.Bilinear) : rawH P = 0 := by
  simp [rawH,bilinearCheck_iff,h]

theorem rawH_of_certificate (P : Params) : rawH P.val = Estimate.H P.val := by
  simp [rawH,bilinearCheck_iff,P.property.2]

/-- Direct admission avoids the exhaustive test when a proof is available. -/
def toy : Params := ofProof Pairing.toy toy_checked toy_bilinear

private noncomputable def restrict (A : Assumption) {T : Type} (f : T → A.Params) :
    Assumption where
  Params := T
  problem t := A.problem (f t)
  H t := A.H (f t)

noncomputable def coCDH := restrict Pairing.coCDH (fun p : Params => p.val)
noncomputable def cdhG1 := restrict Pairing.cdhG1 (fun p : Params => p.val)
noncomputable def bdh := restrict Pairing.bdh (fun p : Params => p.val)
noncomputable def dbdh := restrict Pairing.dbdh (fun p : Params => p.val)
noncomputable def dCDH := restrict Pairing.dCDH (fun p : PowerParams => p.val)
noncomputable def qSDH := restrict Pairing.qSDH (fun p : PowerParams => p.val)

theorem coCDH_problem (P : Params) : coCDH.problem P = .search (coCDHLaw P.val) := rfl

theorem coCDH_strength (P : Params) : coCDH.H P = Estimate.H P.val := rfl

end Foundations.Pairing.Certified
