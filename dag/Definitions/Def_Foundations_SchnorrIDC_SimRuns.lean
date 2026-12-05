import Definitions.Def_Foundations_SchnorrIDC_SimRoutines

/-!
# Schnorr identification, eavesdropping: the routines realize the joint oracle

Boneh–Shoup (v0.6), Theorem 19.3 (p. 761). **`hruns_S`**: the five routines `HfS`
(`Def_Foundations_SchnorrIDC_SimRoutines`) realize the joint oracle `ojS P p ℓ trS`
(`Def_Foundations_SchnorrIDC_SimOracle`) on every handler state whose stored word has at most
`nIn + 1` bits, channel by channel (`runs0` … `runs4`), from the laws of the generic routines
(`fwdRuns_zR`, `fwdRuns_fR`, `fwdRuns_iR`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

namespace Foundations.SchnorrIDR

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open DLog

section Runs

variable {P : ZpParams} {p : ID.Params} {ℓ t : ℕ} {τ : Type}
  (O' : Fin 3 × List Bool → StateT τ PMF (List Bool)) (b : List Bool) (f : Bool) (x : List Bool)

/-- The law the routines must realize. -/
noncomputable def target (o : Fin 5) (s : SchnorrID.SimSt) : τ → PMF ((Fin (nT (McS P ℓ t)) → List Bool) × τ) :=
  fun u => (SchnorrID.ojS P p ℓ (trS P p ℓ t) O' (o, b) (s, u)).map
    fun r => (G (McS P ℓ t) b (lv r.1 (SchnorrID.encSt r.2.1)), r.2.2)

theorem hst_le (hs : x.length ≤ SchnorrID.nIn P p + 1) : (f :: x).length ≤ NsS P p := by
  simp [NsS]; omega

theorem NS_ge : SchnorrID.nIn P p + SchnorrID.kFin P + P.width + ℓ + 4 ≤ NS P p ℓ := le_rfl

theorem BS_ge : NsS P p + 2 * NS P p ℓ + 2 * (pwS P ℓ).length + 2 * ℓ + SchnorrID.lAns P ℓ +
    (McS P ℓ t).time + 10 ≤ BS P p ℓ t := le_rfl

theorem runs0 (hs : x.length ≤ SchnorrID.nIn P p + 1) :
    Relay.FwdRuns O' (HfS P p ℓ t 0) (G (McS P ℓ t) b (lv [] (f :: x)))
      (target (p := p) O' b 0 (f, x)) := by
  have hN := NS_ge (P := P) (p := p) (ℓ := ℓ)
  have hB := BS_ge (P := P) (p := p) (ℓ := ℓ) (t := t)
  have h := fwdRuns_zR (Mc := McS P ℓ t) (w := P.width) (S := SS P) (B := BS P p ℓ t) (F := FS p)
    (N := NS P p ℓ) (pw := pwS P ℓ) (ℓ := ℓ) O' (NsS P p) (by omega) (by omega) b (f :: x)
    (hst_le f x hs)
  have e : target (p := p) (t := t) O' b 0 (f, x) = fun u => ((uniformWord ℓ).bind fun c =>
      ((McS P ℓ t).run (inp (FS p) (NS P p ℓ) (pwS P ℓ) (f :: x).tail c)).map
        fun W => G (McS P ℓ t) b (lv (if hd (f :: x) then [] else ansF P.width (SS P) c W)
          (f :: x))).map fun s => (s, u) := by
    funext u
    cases f
    · have e1 : SchnorrID.ojS P p ℓ (trS P p ℓ t) O' (0, b) ((false, x), u) =
          (trS P p ℓ t x).map fun w => (w, ((false, x), u)) := rfl
      simp only [target, e1, PMF.map_comp, trS, trG, PMF.map_bind, List.tail_cons]
      rfl
    · have e1 : SchnorrID.ojS P p ℓ (trS P p ℓ t) O' (0, b) ((true, x), u) =
          PMF.pure ([], ((true, x), u)) := rfl
      simp only [target, e1, PMF.pure_map]
      have hc : ∀ c, ((McS P ℓ t).run (inp (FS p) (NS P p ℓ) (pwS P ℓ) (true :: x).tail c)).map
          (fun W => G (McS P ℓ t) b (lv (if hd (true :: x) then [] else ansF P.width (SS P) c W)
            (true :: x))) = PMF.pure (G (McS P ℓ t) b (lv [] (true :: x))) := by
        intro c
        simp only [show hd (true :: x) = true from rfl, ↓reduceIte]
        exact PMF.map_const _ _
      simp only [hc, PMF.bind_const, PMF.pure_map]
      rfl
  have eH : HfS P p ℓ t 0 = zR (McS P ℓ t) ℓ (FS p) (NS P p ℓ) (pwS P ℓ) P.width (SS P)
      (BS P p ℓ t) := rfl
  rw [eH, e]
  exact h

theorem runs1 (hs : x.length ≤ SchnorrID.nIn P p + 1) :
    Relay.FwdRuns O' (HfS P p ℓ t 1) (G (McS P ℓ t) b (lv [] (f :: x)))
      (target (p := p) O' b 1 (f, x)) := by
  have hN := NS_ge (P := P) (p := p) (ℓ := ℓ)
  have hB := BS_ge (P := P) (p := p) (ℓ := ℓ) (t := t)
  have h := fwdRuns_fR (Mc := McS P ℓ t) (op := 0) (L := 0) (K := 1) (J := 0)
    (lim := SchnorrID.lAns P ℓ) (N := NS P p ℓ) (B := BS P p ℓ t) (sf := true) O' (NsS P p)
    (by omega) (by omega) (by omega) (by omega) b (f :: x) (hst_le f x hs)
  have e : target (p := p) (t := t) O' b 1 (f, x) =
      fun u => fLaw (Mc := McS P ℓ t) O' 0 0 1 0 (SchnorrID.lAns P ℓ) true b (f :: x) u := by
    funext u
    have e1 : SchnorrID.ojS P p ℓ (trS P p ℓ t) O' (1, b) ((f, x), u) =
        (O' (0, []) u).map fun r => (r.1.take (SchnorrID.lAns P ℓ), ((true, x), r.2)) := rfl
    have hg : gF 1 (b.take (0 + 1)) = true := by
      simp [gF]
    simp only [target, e1, PMF.map_comp, fLaw, hg, if_true, List.take_zero, stC]
    rfl
  have eH : HfS P p ℓ t 1 = fR (McS P ℓ t) 0 0 1 0 (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t)
      true := rfl
  rw [eH, e]
  exact h

theorem runs2 (hs : x.length ≤ SchnorrID.nIn P p + 1) :
    Relay.FwdRuns O' (HfS P p ℓ t 2) (G (McS P ℓ t) b (lv [] (f :: x)))
      (target (p := p) O' b 2 (f, x)) := by
  have hN := NS_ge (P := P) (p := p) (ℓ := ℓ)
  have hB := BS_ge (P := P) (p := p) (ℓ := ℓ) (t := t)
  have hL : SchnorrID.lAns P ℓ = 2 * P.width + 2 * ℓ + 2 * (Schnorr.sc P 0).length + 4 := rfl
  have h := fwdRuns_fR (Mc := McS P ℓ t) (op := 1) (L := P.width) (K := P.width + 1)
    (J := P.width + 1) (lim := SchnorrID.lAns P ℓ) (N := NS P p ℓ) (B := BS P p ℓ t) (sf := false)
    O' (NsS P p) (by omega) (by omega) (by omega) (by omega) b (f :: x) (hst_le f x hs)
  have e : target (p := p) (t := t) O' b 2 (f, x) =
      fun u => fLaw (Mc := McS P ℓ t) O' 1 P.width (P.width + 1) (P.width + 1)
        (SchnorrID.lAns P ℓ) false b (f :: x) u := by
    funext u
    have e1 : SchnorrID.ojS P p ℓ (trS P p ℓ t) O' (2, b) ((f, x), u) =
        (O' (1, b.take (P.width + 1)) u).map
          fun r => (r.1.take (SchnorrID.lAns P ℓ), ((f, x), r.2)) := rfl
    have hg : gF (P.width + 1) (b.take (P.width + 1)) = true := by
      simp [gF]
    simp only [target, e1, PMF.map_comp, fLaw, hg, if_true, List.take_take, min_self, stC]
    rfl
  have eH : HfS P p ℓ t 2 = fR (McS P ℓ t) 1 P.width (P.width + 1) (P.width + 1)
      (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) false := rfl
  rw [eH, e]
  exact h

theorem runs3 (hs : x.length ≤ SchnorrID.nIn P p + 1) :
    Relay.FwdRuns O' (HfS P p ℓ t 3) (G (McS P ℓ t) b (lv [] (f :: x)))
      (target (p := p) O' b 3 (f, x)) := by
  have hN := NS_ge (P := P) (p := p) (ℓ := ℓ)
  have hB := BS_ge (P := P) (p := p) (ℓ := ℓ) (t := t)
  have hL : SchnorrID.lAns P ℓ = 2 * P.width + 2 * ℓ + 2 * (Schnorr.sc P 0).length + 4 := rfl
  have h := fwdRuns_fR (Mc := McS P ℓ t) (op := 2) (L := SchnorrID.kFin P) (K := SchnorrID.kFin P)
    (J := SchnorrID.kFin P + 1) (lim := SchnorrID.lAns P ℓ) (N := NS P p ℓ) (B := BS P p ℓ t)
    (sf := false) O' (NsS P p) (by omega) (by omega) (by omega) (by omega) b (f :: x)
    (hst_le f x hs)
  have e : target (p := p) (t := t) O' b 3 (f, x) =
      fun u => fLaw (Mc := McS P ℓ t) O' 2 (SchnorrID.kFin P) (SchnorrID.kFin P)
        (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ) false b (f :: x) u := by
    funext u
    have e1 : SchnorrID.ojS P p ℓ (trS P p ℓ t) O' (3, b) ((f, x), u) =
        if b.length ≤ SchnorrID.kFin P then
          (O' (2, b) u).map fun r => (r.1.take (SchnorrID.lAns P ℓ), ((f, x), r.2))
        else PMF.pure ([], ((f, x), u)) := rfl
    by_cases hb : b.length ≤ SchnorrID.kFin P
    · have hg : gF (SchnorrID.kFin P) b = true := by
        simp [gF]; omega
      have ht : b.take (SchnorrID.kFin P + 1) = b := List.take_of_length_le (by omega)
      simp only [target, e1, hb, if_true, PMF.map_comp, fLaw, hg, ht, stC]
      rfl
    · have hg : gF (SchnorrID.kFin P) (b.take (SchnorrID.kFin P + 1)) = false := by
        simp [gF]; omega
      simp only [target, e1, hb, if_false, PMF.pure_map, fLaw, hg]
      rfl
  have eH : HfS P p ℓ t 3 = fR (McS P ℓ t) 2 (SchnorrID.kFin P) (SchnorrID.kFin P)
      (SchnorrID.kFin P + 1) (SchnorrID.lAns P ℓ) (NS P p ℓ) (BS P p ℓ t) false := rfl
  rw [eH, e]
  exact h

theorem runs4 (hs : x.length ≤ SchnorrID.nIn P p + 1) :
    Relay.FwdRuns O' (HfS P p ℓ t 4) (G (McS P ℓ t) b (lv [] (f :: x)))
      (target (p := p) O' b 4 (f, x)) := by
  have hN := NS_ge (P := P) (p := p) (ℓ := ℓ)
  have hB := BS_ge (P := P) (p := p) (ℓ := ℓ) (t := t)
  have h := fwdRuns_iR (Mc := McS P ℓ t) (L := SchnorrID.nIn P p) (N := NS P p ℓ)
    (B := BS P p ℓ t) O' (NsS P p) (by omega) (by simp only [NsS] at hB; omega) (by omega) b f x
    (hst_le f x hs)
  have e : target (p := p) (t := t) O' b 4 (f, x) =
      fun u => PMF.pure (G (McS P ℓ t) b (lv [] (f :: b.take (SchnorrID.nIn P p + 1))), u) := by
    funext u
    have e1 : SchnorrID.ojS P p ℓ (trS P p ℓ t) O' (4, b) ((f, x), u) =
        PMF.pure ([], ((f, b.take (SchnorrID.nIn P p + 1)), u)) := rfl
    simp only [target, e1, PMF.pure_map]
    rfl
  have eH : HfS P p ℓ t 4 = iR (McS P ℓ t) (SchnorrID.nIn P p) (NS P p ℓ) (BS P p ℓ t) := rfl
  rw [eH, e]
  exact h

/-- **The routines realize the joint oracle.** -/
theorem hruns_S (o : Fin 5) (s : SchnorrID.SimSt) (hs : s.2.length ≤ SchnorrID.nIn P p + 1) :
    Relay.FwdRuns O' (HfS P p ℓ t o) (Inline.layout b [] (SchnorrID.encSt s))
      (fun u => (SchnorrID.ojS P p ℓ (trS P p ℓ t) O' (o, b) (s, u)).map
        fun r => (Inline.layout b r.1 (SchnorrID.encSt r.2.1), r.2.2)) := by
  rw [layout_G (Mc := McS P ℓ t)]
  simp only [layout_G (Mc := McS P ℓ t)]
  obtain ⟨f, x⟩ := s
  show Relay.FwdRuns O' (HfS P p ℓ t o) (G (McS P ℓ t) b (lv [] (f :: x)))
    (target (p := p) O' b o (f, x))
  fin_cases o
  · exact runs0 O' b f x hs
  · exact runs1 O' b f x hs
  · exact runs2 O' b f x hs
  · exact runs3 O' b f x hs
  · exact runs4 O' b f x hs

end Runs

end Foundations.SchnorrIDR
