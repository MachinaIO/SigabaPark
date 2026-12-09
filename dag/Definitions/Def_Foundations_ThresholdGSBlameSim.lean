import Definitions.Def_Foundations_ThresholdGSValidation

/-! A simulator for the pairing-free GS combiner in Sections 22.3.5–6.
It gets the ordinary decryption and recomputes the public blame predicate,
without any decryption shares. On certified reports it agrees even on an
invalid ciphertext or a coalition containing several bad reports. -/
namespace Foundations.ThresholdGSBlameSim
open ThresholdGSValidation Cslib.Crypto.Protocols.SecretSharing
open ThresholdElGamalFull (power)
variable {q N : ℕ} [Fact q.Prime] {G M P : Type} [CommGroup G]

def simulate (verify : G → G → G → P → Bool) (ctOK : Bool) (u : Fin N → G)
    (v : G) (J : Finset (Fin N)) (w : J → Report G P) (ordinary : Option M) :
    Sum (Finset J) (Option M) :=
  if !ctOK then .inr none else if (bad verify u v J w).Nonempty then .inl (bad verify u v J w)
  else .inr ordinary

theorem exact_view (p : Shamir.Params (ZMod q) (Fin N)) (a : ZMod q) (r : Shamir.Randomness p)
    (verify : G → G → G → P → Bool) (ctOK : Bool) (g v : G) (hv : v^q=1)
    (dec : G → M) (J : Finset (Fin N)) (hj : p.threshold<J.card) (w : J → Report G P)
    (hc : certified verify g v (Shamir.share p r a) J w) :
    let u := fun i => power g (Shamir.share p r a i)
    combine p verify ctOK u v dec J w = simulate verify ctOK u v J w (regular ctOK dec v a) := by
  intro u
  cases hb : ctOK with
  | false => simp [combine,simulate,hb]
  | true =>
    by_cases bads : (bad verify u v J w).Nonempty
    · simp [combine,simulate,hb,bads]
    · have h := agrees p verify true g v hv a r dec J hj w (some (dec (ThresholdElGamalFull.interpolateGroup (fun j : J => p.point j) 0 (fun j => ((w j).map Prod.fst).getD 1)))) hc (by change combine p verify true u v dec J w = _; simp [combine,bads])
      simp [combine,simulate,bads,hb,h]

end Foundations.ThresholdGSBlameSim
