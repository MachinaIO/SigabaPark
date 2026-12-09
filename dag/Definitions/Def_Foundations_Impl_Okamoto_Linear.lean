import Definitions.Def_Foundations_Impl_Schnorr

/-!
# Linear Sigma protocols over a prime-order subgroup

Boneh–Shoup §§19.5.1–19.5.3, pp. 775–778. Exponent coordinates give a common
proof of the representation and DH-triple protocols. Group coordinates are
encoded by modular exponentiation, so only group elements occur on the wire.
-/

namespace Foundations.LinearSigma

open SigabaNeo DLog
open scoped ENNReal

variable {P : ZpParams}

/-- Scalar words and group words have different encodings. -/
def scalarWord (P : ZpParams) (hv : P.Valid) : ZMod P.q ↪ List Bool := by
  letI := Schnorr.fact_q hv
  exact ⟨fun a => Schnorr.sc P a.val, fun a b h =>
    ZMod.val_injective _ (Schnorr.sc_inj P (ZMod.val_lt a) (ZMod.val_lt b) h)⟩

def groupWord (P : ZpParams) (hv : P.Valid) : ZMod P.q ↪ List Bool := by
  letI := Schnorr.fact_p hv
  letI := Schnorr.fact_q hv
  refine ⟨fun a => Schnorr.grp P (Schnorr.gen P ^ a.val).val, fun a b h => ?_⟩
  have e := ZMod.val_injective _ (Schnorr.grp_inj P (ZMod.val_lt _) (ZMod.val_lt _) h)
  simpa using (Schnorr.gen_pow_eq_iff hv _ _).mp e


/-- The group element transmitted for an exponent coordinate. -/
def groupElt (P : ZpParams) (a : ZMod P.q) : ZMod P.p := Schnorr.gen P ^ a.val

theorem groupElt_injective (hv : P.Valid) : Function.Injective (groupElt P) := by
  haveI := Schnorr.fact_q hv
  intro a b h
  simpa using (Schnorr.gen_pow_eq_iff hv _ _).mp h

theorem groupElt_add (hv : P.Valid) (a b : ZMod P.q) :
    groupElt P (a+b) = groupElt P a * groupElt P b := by
  haveI := Schnorr.fact_q hv
  simp [groupElt,ZMod.val_add,Schnorr.gen_pow_mod hv,pow_add]

theorem groupElt_mul (hv : P.Valid) (a b : ZMod P.q) :
    groupElt P (a*b) = groupElt P a ^ b.val := by
  simp [groupElt,ZMod.val_mul,Schnorr.gen_pow_mod hv,pow_mul]

/-- Every element of the certified subgroup has a coordinate. -/
theorem groupElt_covers (hv : P.Valid) (y : Schnorr.Stmt P) :
    ∃ a : ZMod P.q, groupElt P a = (y.val : ZMod P.p) := by
  obtain ⟨n,hn⟩ := Schnorr.stmt_cast y
  exact ⟨n, by rw [groupElt,ZMod.val_natCast,Schnorr.gen_pow_mod hv,hn]⟩

def pairWord {X Y : Type} (f : X ↪ List Bool) (g : Y ↪ List Bool) : X × Y ↪ List Bool where
  toFun v := encodeTuple [f v.1, g v.2]
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have e := encodeTuple_injective h
    simp only [List.cons.injEq, and_true] at e
    exact Prod.ext (f.injective e.1) (g.injective e.2)

noncomputable def draw (q t : ℕ) : PMF (ZMod q) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin (2^t))).map fun r => (r.val : ZMod q)

theorem draw_shift {q : ℕ} [NeZero q] {B : Type} (t : ℕ) (v : ZMod q) (f : ZMod q → B) :
    SigmaProtocol.StatClose ((draw q t).map f) ((draw q t).map fun x => f (x + v))
      ((q : ℝ≥0∞) / 2^t) := by
  intro E
  have h := Schnorr.shift_close t v.val (fun n => f (n : ZMod q)) E
  have hb : (v.val : ℝ≥0∞) / 2^t ≤ (q : ℝ≥0∞) / 2^t := by
    gcongr
    exact_mod_cast (ZMod.val_lt v).le
  simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h
  simp only [draw, PMF.map_comp, Function.comp_def]
  exact ⟨h.2.trans (add_le_add le_rfl hb), h.1.trans (add_le_add le_rfl hb)⟩

section Linear

variable {q : ℕ} [Fact q.Prime] {X V Y : Type}
  [AddCommGroup X] [Module (ZMod q) X] [AddCommGroup V] [Module (ZMod q) V]

structure Model (q : ℕ) (X V Y : Type) [AddCommGroup X] [Module (ZMod q) X]
    [AddCommGroup V] [Module (ZMod q) V] where
  xword : X ↪ List Bool
  vword : V ↪ List Bool
  yword : Y ↪ List Bool
  desc : List Bool
  linear : Y → X →ₗ[ZMod q] V
  target : Y → V

variable (M : Model q X V Y)

abbrev Model.rel : SigmaProtocol.Relation where
  X := X
  Y := Y
  encX := M.xword
  encY := M.yword
  desc := M.desc
  rel x y := M.linear y x = M.target y

def challenge (q : ℕ) (c : List Bool) : ZMod q := Schnorr.cval c

variable (p : SigmaProtocol.Params) (μ : PMF X) (I : Impl SigmaProtocol.sig)

structure Laws : Prop where
  commit : ∀ x y, SigmaProtocol.commit (R := M.rel) p I x y =
    μ.map fun r => (M.vword (M.linear y r), M.xword r)
  respond : ∀ (x : X) (y : Y) (r : X) c, SigmaProtocol.IsChal p c →
    SigmaProtocol.respond (R := M.rel) p I x y (M.xword r) c =
      PMF.pure (M.xword (r + challenge q c • x))
  verify : ∀ y u c z, SigmaProtocol.IsChal p c →
    (SigmaProtocol.Accepting (R := M.rel) p I y u c z ↔
      ∃ (b : V) (a : X), u = M.vword b ∧ z = M.xword a ∧ M.linear y a = b + challenge q c • M.target y)
  extract : ∀ y b a a' c c', SigmaProtocol.IsChal p c → SigmaProtocol.IsChal p c' → c ≠ c' →
    SigmaProtocol.extract (R := M.rel) p I y (M.vword b) c (M.xword a) c' (M.xword a') =
      PMF.pure (M.xword ((challenge q c - challenge q c')⁻¹ • (a - a')))
  simulate : ∀ y c, SigmaProtocol.IsChal p c →
    SigmaProtocol.simulate (R := M.rel) p I y c =
      μ.map fun a => (M.vword (M.linear y a - challenge q c • M.target y), M.xword a)

variable {M p μ I}

theorem honest (h : Laws M p μ I) (x : X) (y : Y) {c : List Bool} (hc : SigmaProtocol.IsChal p c) :
    SigmaProtocol.honestGiven (R := M.rel) p I x y c =
      μ.map fun r => (M.vword (M.linear y r), M.xword (r + challenge q c • x)) := by
  rw [SigmaProtocol.honestGiven, h.commit, PMF.bind_map, ← PMF.bind_pure_comp]
  apply Schnorr.bind_congr_on_support
  intro r _
  simp only [Function.comp_apply, h.respond x y r c hc, PMF.pure_map]

theorem correct (h : Laws M p μ I) : SigmaProtocol.Correct M.rel p I := by
  intro x y hxy c hc tz ht
  rw [honest h x y hc, PMF.support_map] at ht
  obtain ⟨r, _, rfl⟩ := ht
  rw [h.verify _ _ _ _ hc]
  exact ⟨_, _, rfl, rfl, by simp [show M.linear y x = M.target y from hxy]⟩

theorem sound (h : Laws M p μ I) (hq : 2^p.chalLen ≤ q) : SigmaProtocol.SpecialSound M.rel p I := by
  intro y b c z c' z' hc hc' hn ha ha' w hw
  obtain ⟨v,a,rfl,rfl,e⟩ := (h.verify _ _ _ _ hc).mp ha
  obtain ⟨v',a',ev,rfl,e'⟩ := (h.verify _ _ _ _ hc').mp ha'
  have := M.vword.injective ev
  subst v'
  rw [h.extract _ _ _ _ _ _ hc hc' hn, PMF.support_pure, Set.mem_singleton_iff] at hw
  subst w
  have hd : challenge q c - challenge q c' ≠ 0 := by
    intro hz
    have hcc := (ZMod.natCast_eq_natCast_iff' ..).mp (sub_eq_zero.mp hz)
    have hlt (d : List Bool) (hd : SigmaProtocol.IsChal p d) : Schnorr.cval d < q :=
      (Schnorr.cval_lt d).trans_le (hd ▸ hq)
    rw [Nat.mod_eq_of_lt (hlt c hc), Nat.mod_eq_of_lt (hlt c' hc')] at hcc
    exact hn (Schnorr.cval_inj _ _ (hc.trans hc'.symm) hcc)
  refine ⟨_, rfl, ?_⟩
  change M.linear y _ = M.target y
  rw [map_smul, map_sub, e, e', add_sub_add_left_eq_sub, ← sub_smul, ← mul_smul, inv_mul_cancel₀ hd, one_smul]

theorem shvzk (h : Laws M p μ I)
    (hb : ∀ (s : X) (f : X → List Bool × List Bool), SigmaProtocol.StatClose
      (μ.map f) (μ.map fun r => f (r+s)) ((2 : ℝ≥0∞)^p.secBits)⁻¹) :
    SigmaProtocol.SpecialSHVZK M.rel p I := by
  constructor
  · intro y c hc tz ht
    rw [h.simulate _ _ hc, PMF.support_map] at ht
    obtain ⟨a, _, rfl⟩ := ht
    rw [h.verify _ _ _ _ hc]
    exact ⟨_, _, rfl, rfl, (sub_add_cancel _ _).symm⟩
  · intro x y hxy c hc
    rw [h.simulate _ _ hc, honest h x y hc]
    simpa only [map_add, map_smul, show M.linear y x = M.target y from hxy, add_sub_cancel_right]
      using hb (challenge q c • x) (fun a => (M.vword (M.linear y a - challenge q c • M.target y), M.xword a))

end Linear
end Foundations.LinearSigma
