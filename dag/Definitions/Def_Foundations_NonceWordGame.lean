import Definitions.Def_Foundations_NonceWordFilter

/-! # The native nonce-MAC game as a bounded typed experiment
The final output is checked even when a caller returns an arbitrary word.
Freshness is evaluated against the ordered triples that were actually signed. -/
namespace Foundations.NonceWordGame
open SigabaNeo Cslib NonceWordFilter

noncomputable def score {p : NonceMAC.Params} {Y : Type} (enc : Y → W) (f : Args p → Y)
    (z : W × Signed) : Bool :=
  match decodeArgs 3 z.1 with
  | some [m,t,v] => if h : NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v then
      decide ((m,t,v) ∉ z.2 ∧ t = enc (f (⟨m,h.1⟩,⟨v,h.2⟩))) else false
  | _ => false

theorem terminal {Y : Type} (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (k : W) (enc : Y → W)
    (f : Args p → Y) (check : ∀ (v : Args p) t, NonceMAC.accepts p I k v.1.val t v.2.val =
      PMF.pure (decide (t = enc (f v)))) (z : W × Signed) :
    NonceMAC.forgeryWins p I k z.2 z.1 = PMF.pure (score enc f z) := by
  unfold NonceMAC.forgeryWins score
  cases h : decodeArgs 3 z.1 with
  | none => rfl
  | some xs =>
    rcases xs with _|⟨m,_|⟨t,_|⟨v,_|xs⟩⟩⟩ <;> try rfl
    dsimp only
    by_cases hv : NonceMAC.IsMsg p m ∧ NonceMAC.IsNonce p v
    · rw [dif_pos hv]
      by_cases fresh : (m,t,v) ∈ z.2
      · simp [fresh]
      · rw [if_pos ⟨hv.1,hv.2,fresh⟩,check (⟨m,hv.1⟩,⟨v,hv.2⟩)]
        simp only [fresh,not_false_eq_true,true_and]
    · rw [dif_neg hv,if_neg (fun h => hv ⟨h.1,h.2.1⟩)]

theorem law {Y : Type} (p : NonceMAC.Params) (I : Impl NonceMAC.sig) (enc : Y → W)
    (f : W → Args p → Y)
    (sign : ∀ k, k.length=p.keyLen → ∀ v : Args p, NonceMAC.sign p I k v.1.val v.2.val =
      PMF.pure (enc (f k v)))
    (check : ∀ k, k.length=p.keyLen → ∀ (v : Args p) t, NonceMAC.accepts p I k v.1.val t v.2.val =
      PMF.pure (decide (t = enc (f k v)))) (A : Machine 1) :
    let a := adapt (p:=p) enc (A.machine.runOracle A.time (NonceMAC.paramsWord p)) []
    a.IsQueryBounded A.time ∧ NonceMAC.forgeExp p I A = (uniformWord p.keyLen).bind fun k =>
      (evaluate (f k) a).map (score enc (f k)) := by
  refine ⟨queries enc _ [] A.time (Turing.MultiTapePTM.query_bounds_runOracle _ _ _).1,?_⟩
  unfold NonceMAC.forgeExp
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have len := BitString.length_of_mem_support_uniformList hk
  rw [Machine.runWith,exact_run p I k enc (f k) (sign k len)]
  simp only [terminal p I k enc (f k) (check k len)]
  rfl

end Foundations.NonceWordGame
