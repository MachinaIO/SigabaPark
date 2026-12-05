import Definitions.Def_Foundations_OneAssociatedForgery

/-! All input words for the decryption-query comparison. Quantify separately
the verification mass outside the MAC challenger message domain. -/
namespace Foundations.OneAssociatedWire
open SigabaNeo OneAssociatedCandidate OneAssociatedForgery
open scoped ENNReal

noncomputable def pair (q : W) : Option (W × W) :=
  match decodeArgs 2 q with
  | some [a,b] => some (a,b)
  | _ => none
noncomputable def parse (q : W) : Option Entry := do
  let (w,d) ← pair q
  let (c,t) ← pair w
  return ⟨c,t,d⟩

theorem pair_some {q a b : W} (h : pair q=some (a,b)) : encodeTuple [a,b]=q := by
  unfold pair at h
  split at h
  next x y eq => cases h; exact (EtM.decodeArgs_some eq).2
  next => contradiction

theorem parse_some {q : W} {r : Entry} (h : parse q=some r) : cipher r=q := by
  unfold parse at h
  cases h₁ : pair q with
  | none => simp [h₁] at h
  | some v =>
    obtain ⟨w,d⟩ := v
    cases h₂ : pair w with
    | none => simp [h₁,h₂] at h
    | some v =>
      obtain ⟨c,t⟩ := v
      simp [h₁,h₂] at h
      subst r
      simp [cipher,pair_some h₁,pair_some h₂]

theorem malformed (p : OneAssociatedGame.Params) (E : Impl Cipher.sig) (M : Impl MAC.sig)
    (k : W × W) (rs : List Entry) (q : W) (h : parse q=none) : queryWin p E M k rs q=0 := by
  unfold queryWin OneAssociatedGame.oracle
  simp only [show (1 : Fin 2) ≠ 0 by decide,if_false]
  split
  next w d outer =>
    have hw : pair w=none := by
      have hp : pair q=some (w,d) := by simp [pair,outer]
      cases hh : pair w with
      | none => rfl
      | some v => simp [parse,hp,hh] at h
    split
    · simp [PMF.pure_map,AuthenticatedRejection.validReply]
    · unfold OneAssociatedGame.decrypt
      split
      next c t inner => simp [pair,inner] at hw
      next => simp [PMF.pure_map,AuthenticatedRejection.validReply]
  next => simp [PMF.pure_map,AuthenticatedRejection.validReply]

noncomputable def candidate (q : W) := ((parse q).map (fun r => word (signed r))).getD []

theorem outside (p : OneAssociatedGame.Params) (E : Impl Cipher.sig) (M : Impl MAC.sig)
    (k : W × W) (rs : List Entry) (r : Entry) :
    queryWin p E M k rs (cipher r) ≤ MAC.accepts p.mac M k.2 (signed r).1 r.t true := by
  unfold queryWin OneAssociatedGame.oracle
  simp only [show (1 : Fin 2) ≠ 0 by decide,if_false,cipher,EtM.decodeArgs_pair]
  by_cases h : encodeTuple [encodeTuple [r.c,r.t],r.d] ∈ rs.map cipher ∨ r.d.length ∉ p.adLens
  · change ((if encodeTuple [encodeTuple [r.c,r.t],r.d] ∈ rs.map cipher ∨ r.d.length ∉ p.adLens then _ else _ : PMF (W × List W)).map _) true ≤ _
    rw [if_pos h]; simp [PMF.pure_map,AuthenticatedRejection.validReply]
  · change ((if encodeTuple [encodeTuple [r.c,r.t],r.d] ∈ rs.map cipher ∨ r.d.length ∉ p.adLens then _ else _ : PMF (W × List W)).map _) true ≤ _
    rw [if_neg h,PMF.map_comp]
    exact decrypt_le p E M k r

theorem bound (p : OneAssociatedGame.Params) (E : Impl Cipher.sig) (M : Impl MAC.sig)
    (k : W × W) (rs : List Entry) (q : W) :
    queryWin p E M k rs q ≤ MAC.forgeryWins p.mac M k.2 (rs.reverse.map signed) (candidate q) true +
      ((parse q).elim 0 fun r => if MAC.IsMsg p.mac (signed r).1 then 0 else
        MAC.accepts p.mac M k.2 (signed r).1 r.t true) := by
  cases h : parse q with
  | none => simp [malformed p E M k rs q h]
  | some r =>
    by_cases hm : MAC.IsMsg p.mac (signed r).1
    · simp only [candidate,h,Option.map_some,Option.getD_some,Option.elim_some,hm,ite_true,add_zero]
      exact (parse_some h) ▸ dominates p E M k rs r hm
    · simp only [Option.elim_some,hm,ite_false]
      exact ((parse_some h) ▸ outside p E M k rs r).trans (le_add_self)

end Foundations.OneAssociatedWire
