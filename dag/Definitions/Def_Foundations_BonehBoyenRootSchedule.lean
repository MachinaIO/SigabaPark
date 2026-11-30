import Definitions.Def_Foundations_BonehBoyenPolynomialOracle

/-! # Two embeddings for an adaptive BB signing schedule
Each accepted query consumes the next precomputed quotient point. The first
embedding programs m+βr. The second programs (m+α)/r. The collision formulas
recover the secret coefficient from a fresh colliding nonce/message pair.
-/
namespace Foundations.BonehBoyen.RootSchedule
open SigabaNeo Cslib
variable {F G : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]

def response (swap : Bool) (δ m root : F) (Q : G) : F × G :=
  if swap then let r := (m+δ)/root; (r,r⁻¹ • Q) else ((root-m)/δ,Q)

theorem first (a δ h m u : F) (B : G) (hd : δ≠0) :
    response false δ m u ((h/(a+u)) • B) =
      let r := (u-m)/δ
      (r,bbSign a δ h m r • B) := by
  simp only [response,Bool.false_eq_true,ite_false,bbSign]
  congr 2
  field_simp [hd]
  ring_nf

theorem second (a δ h m u : F) (B : G) (hu : u≠0) (hm : m+δ≠0) :
    response true δ m u ((h/(a+u)) • B) =
      let r := (m+δ)/u
      (r,bbSign δ a h m r • B) := by
  simp only [response,ite_true,smul_smul,bbSign]
  let r := (m+δ)/u
  have hr : r≠0 := div_ne_zero hm hu
  have eq : δ+r*a+m=r*(a+u) := by
    dsimp [r];field_simp;ring
  change (r,(r⁻¹*(h/(a+u))) • B)=(r,(h/(δ+r*a+m)) • B)
  rw [eq]
  simp only [div_eq_mul_inv,mul_inv_rev];ring_nf

/-- For a precomputed slot, only its tag and its group point are accessible
to the responder. On a repeated message a fresh slot is consumed. -/
noncomputable def oracle (p : Signature.Params) (slots : List (F × G)) (swap : Bool) (δ : F)
    (read : Word → F) (enc : F × G → Word) (q : AdaptiveForgery.Port) (l : AdaptiveForgery.Journal) :
    PMF (Word × AdaptiveForgery.Journal) :=
  if Signature.IsMsg p q.2 then
    match slots[l.length]? with
    | none => PMF.pure ([],l)
    | some (tag,Q) =>
      if swap && decide (tag=0 ∨ read q.2+δ=0) then PMF.pure ([],l) else
        let w := enc (response swap δ (read q.2) tag Q)
        PMF.pure (w,l++[(q.2,w)])
  else PMF.pure ([],l)

def slots (a h : F) (B : G) (us : List F) := us.map fun u => (u,(h/(a+u)) • B)

noncomputable def reference (p : Signature.Params) (tags : List F) (swap : Bool) (a δ h : F)
    (B : G) (read : Word → F) (enc : F × G → Word) (q : AdaptiveForgery.Port) (l : AdaptiveForgery.Journal) :=
  if Signature.IsMsg p q.2 then
    match tags[l.length]? with
    | none => PMF.pure ([],l)
    | some u =>
      if swap && decide (u=0 ∨ read q.2+δ=0) then PMF.pure ([],l) else
      let m := read q.2
      let r := if swap then (m+δ)/u else (u-m)/δ
      let w := enc (r,(if swap then bbSign δ a h m r else bbSign a δ h m r) • B)
      PMF.pure (w,l++[(q.2,w)])
  else PMF.pure ([],l)

theorem transcript (p : Signature.Params) (tags : List F) (swap : Bool) (a δ h : F)
    (hd : δ≠0) (B : G) (read : Word → F) (enc : F × G → Word)
    (pk : Word) (A : Machine 1) :
    A.runWith (oracle p (slots a h B tags) swap δ read enc) (encodeTuple [Signature.paramsWord p,pk]) [] =
      A.runWith (reference p tags swap a δ h B read enc) (encodeTuple [Signature.paramsWord p,pk]) [] := by
  congr 1
  funext q l
  simp only [oracle,reference,slots,List.getElem?_map]
  by_cases legal : Signature.IsMsg p q.2
  · simp only [ite_eq_left legal]
    cases en : tags[l.length]? with
    | none => rfl
    | some u =>
      cases swap
      · simp [first a δ h (read q.2) u B hd]
      · by_cases bad : u=0 ∨ read q.2+δ=0
        · simp [bad]
        · push_neg at bad
          simp [bad.1,bad.2,second a δ h (read q.2) u B bad.1 bad.2]
  · simp [legal]

theorem collision (a β m r m' r' : F) (fresh : (m,r)≠(m',r')) :
    (m+β*r=m'+β*r' → r≠r' ∧ β=(m'-m)/(r-r')) ∧
    (r≠0 → r'≠0 → (m+a)/r=(m'+a)/r' → r≠r' ∧ a=(r*m'-r'*m)/(r'-r)) := by
  constructor
  · intro eq
    have ne : r≠r' := by
      rintro rfl
      exact fresh (Prod.ext (add_right_cancel eq) rfl)
    refine ⟨ne,(eq_div_iff (sub_ne_zero.mpr ne)).mpr ?_⟩
    linear_combination eq
  · intro hr hr' eq
    have cross := (div_eq_div_iff hr hr').mp eq
    have ne : r≠r' := by
      rintro rfl
      exact fresh (Prod.ext (add_right_cancel (mul_right_cancel₀ hr cross)) rfl)
    refine ⟨ne,(eq_div_iff (sub_ne_zero.mpr ne.symm)).mpr ?_⟩
    linear_combination cross

end Foundations.BonehBoyen.RootSchedule
