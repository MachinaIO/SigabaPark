import Definitions.Def_Foundations_ECBCMixedGuess
import Definitions.Def_Foundations_ECBCMixedRouter

/-! Strong forgery as the output of an explicit bounded-length tape relay. -/
namespace Foundations.ECBCMixedChecker
open SigabaNeo Cslib Turing TRelay PRFMAC PrefixCBCExpansion HashComposeMachineView
open ECBCMixedPackage (raw)
open ECBCMixedRouter (router sound accepts checker)
open PRFMAC.TapeRed (decodeArgs_encodeTuple decodeArgs_two)
variable {n L : ℕ}

noncomputable def oracle (f : Relay.WordLe n → Block L) (q : Fin 1 × W) (s : Unit) : PMF (W × Unit) :=
  PMF.pure (raw f q.2,s)

noncomputable def finish (f : Relay.WordLe n → Block L) (acc : Bool) (xx v : W) (hh : List W) (_ : Unit) : PMF (W × Unit) :=
  if acc then (if xx ∈ hh then PMF.pure ([false],()) else PMF.pure ([decide (raw f xx=v)],()))
  else PMF.pure ([false],())

noncomputable def signedOf (f : Relay.WordLe n → Block L) (h : List (Fin 1 × List Bool)) : List (List Bool × List Bool) :=
  h.filterMap fun q => if q.2.length ≤ n then some (q.2, raw f q.2) else none

theorem mem_signedOf (f : Relay.WordLe n → Block L) (h : List (Fin 1 × List Bool)) (m t : List Bool) :
    (m, t) ∈ signedOf f h ↔ m.length ≤ n ∧ m ∈ h.map Prod.snd ∧ t = raw f m := by
  unfold signedOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨q, hq, he⟩
    split_ifs at he with hl
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hl, List.mem_map_of_mem hq, rfl⟩
  · rintro ⟨hl, hm, rfl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact ⟨q, hq, by rw [if_pos hl]⟩

/-- The verdict: `encodeTuple [m, t]` with `|m| = n`, `(m, t)` not signed and `g(m) = t`. -/
noncomputable def V (f : Relay.WordLe n → Block L) (w : List Bool) (h : List (Fin 1 × List Bool)) : Bool :=
  match decodeArgs 2 w with
  | some [m, t] => decide (m.length ≤ n ∧ (m, t) ∉ signedOf f h ∧ raw f m = t)
  | _ => false

/-- **The game's verdict.** -/
theorem winsWith_eq (f : Relay.WordLe n → Block L) (p : MAC.Params) (valid : ∀ x,MAC.IsMsg p x ↔ x.length≤n) (w : List Bool) (h : List (Fin 1 × List Bool)) :
    winsWith p (accLaw (fun x => PMF.pure (raw f x))) (signedOf f h) w = PMF.pure (V f w h) := by
  unfold winsWith V
  rcases hd : decodeArgs 2 w with _ | xs
  · rfl
  · obtain ⟨m, t, rfl, -⟩ := decodeArgs_two hd
    simp only
    by_cases hc : MAC.IsMsg p m ∧ (m, t) ∉ signedOf f h
    · rw [if_pos hc]
      have hm : m.length ≤ n := (valid _).mp hc.1
      rw [accLaw, PMF.pure_map]
      congr 1
      simp [hm, hc.2]
    · rw [if_neg hc]
      congr 1
      rw [valid] at hc
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro h1 h2
      exact absurd ⟨h1, h2⟩ hc

/-- **The tape relay's verdict is the game's.** -/
theorem tverdict (f : Relay.WordLe n → Block L) (w : List Bool) (h : List (Fin 1 × List Bool)) :
    finish f ((router n L).acc ((router n L).ouRun w)) ((router n L).xw w) ((router n L).vw w)
      (h.map Prod.snd) () = PMF.pure ([V f w h], ()) := by
  unfold finish
  by_cases hacc : (router n L).acc ((router n L).ouRun w) = true
  · rw [if_pos hacc]
    obtain ⟨m, t, rfl, hm, ht, hx, hv⟩ := sound n L _ hacc
    rw [hx, hv]
    have hd : decodeArgs 2 (encodeTuple [m, t]) = some [m, t] := decodeArgs_encodeTuple [m, t]
    unfold V
    rw [hd]
    simp only
    by_cases hmem : m ∈ h.map Prod.snd
    · rw [if_pos hmem]
      have hno : ¬ (m.length ≤ n ∧ (m, t) ∉ signedOf f h ∧ raw f m = t) := by
        rintro ⟨-, hns, hgt⟩
        exact hns ((mem_signedOf f h m t).mpr ⟨hm, hmem, hgt.symm⟩)
      simp only [hno, decide_false]
    · rw [if_neg hmem]
      congr 3
      have hns : (m, t) ∉ signedOf f h := by
        rw [mem_signedOf]; rintro ⟨-, h2, -⟩; exact hmem h2
      simp [hm, hns]
  · rw [if_neg hacc]
    congr 3
    unfold V
    rcases hd : decodeArgs 2 w with _ | xs
    · rfl
    · obtain ⟨m, t, rfl, hw⟩ := decodeArgs_two hd
      simp only
      symm
      simp only [decide_eq_false_iff_not, not_and]
      intro hm _ hgt
      apply hacc
      rw [hw]
      exact accepts n L m t hm (by rw [← hgt, show (raw f m).length=L by simp [raw,hm,PRF.funWord_length]])

theorem run (p : MAC.Params) (valid : ∀ x, MAC.IsMsg p x ↔ x.length≤n)
    (f : Relay.WordLe n → Block L) (A : Machine 1) (input : W) :
    (checker p n L A).runWith (oracle f) input () =
      (gameWith p (fun x => PMF.pure (raw f x)) A).map (fun b => ([b],())) := by
  have hF : ∀ acc xx v hh b s, finLaw (oracle f) acc xx v hh b s =
      finish f acc xx v hh s := by
    intro acc xx v hh b s
    rw [finLaw_unit]
    simp only [oracle,finish,PMF.pure_map]
    <;> rfl
  rw [checker, runWith_trelay_of_flush (oracle f) (router n L) (ECBCMixedRouter.bounded n L) A _ _ hF]
  have hB : ∀ r : List Bool × Unit × List (Fin 1 × List Bool),
      finish f ((router n L).acc ((router n L).ouRun r.1)) ((router n L).xw r.1)
        ((router n L).vw r.1) (r.2.2.map Prod.snd) r.2.1 = PMF.pure ([V f r.1 r.2.2], ()) :=
    fun r => tverdict f r.1 r.2.2
  have hcond : ∀ q (sh : Unit × List (Fin 1 × List Bool)),
      gameOracle p (fun x => PMF.pure (raw f x)) q (signedOf f sh.2) =
        (Relay.histO (oracle f) q sh).map fun r => (r.1, signedOf f r.2.2) := by
    intro q sh
    unfold gameOracle Relay.histO
    simp only [oracle,PMF.pure_map]
    by_cases hq : q.2.length ≤ n
    · rw [if_pos ((valid _).mpr hq)]
      congr 2
      simp [signedOf, List.filterMap_append, hq]
    · rw [if_neg (fun h => hq ((valid _).mp h)), show raw f q.2=[] by simp [raw,hq]]
      congr 2
      simp [signedOf, List.filterMap_append, hq]
  have hG : gameWith p (fun x => PMF.pure (raw f x)) A =
      (A.runWith (Relay.histO (oracle f)) (MAC.paramsWord p)
        ((), [])).bind (fun r => PMF.pure (V f r.1 r.2.2)) := by
    unfold gameWith forgeWith
    have hc := Relay.runWith_stateMap (Relay.histO (oracle f))
      (gameOracle p (fun x => PMF.pure (raw f x)))
      (fun sh => signedOf f sh.2) hcond (A.machine.runOracle A.time
        (MAC.paramsWord p)) ((), [])
    rw [Machine.runWith, show ([] : List (List Bool × List Bool)) =
      signedOf f (((), []) : Unit × List (Fin 1 × List Bool)).2 from rfl, hc, PMF.bind_map,
      Machine.runWith]
    exact congrArg _ (funext fun r => winsWith_eq f p valid r.1 r.2.2)
  have hBd : ((A.runWith (Relay.histO (oracle f))
      (MAC.paramsWord p) ((), [])).bind fun r =>
        finish f ((router n L).acc ((router n L).ouRun r.1)) ((router n L).xw r.1)
          ((router n L).vw r.1) (r.2.2.map Prod.snd) r.2.1) =
      (gameWith p (fun x => PMF.pure (raw f x)) A).map (fun b => ([b], ())) := by
    rw [hG, PMF.map_bind]
    exact congrArg _ (funext fun r => by rw [hB r, PMF.pure_map])
  exact hBd
end Foundations.ECBCMixedChecker
