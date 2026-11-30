import Definitions.Def_Foundations_ThresholdRSAThreeFullCPA

/-! Exercise 22.9(a,b). Use exactly one exponent per server. Keeping the
first component of servers zero and one in the two-split experiment gives
the book's two-share interface; the independent second mask is hidden. -/
namespace Foundations.ThresholdRSATwoFull
open Cslib Foundations.ThresholdRSAThree
open Foundations.ThresholdRSAThreeResidues
variable {n : ℕ} [NeZero n] {Msg Ct : Type}

def key (d u : ℤ) (i : Fin 2) := if i=0 then u else u-d

def projectKey (d u v : ℤ) (i : Fin 2) : (keys d u v i.castSucc).1 = key d u i := by
  fin_cases i <;> rfl

noncomputable def response2 (c : ZMod n) (k : ℤ) := (respond c (k,0)).1

theorem projectResponse (c : ZMod n) (k : ℤ × ℤ) : (respond c k).1 = response2 c k.1 := by
  classical
  by_cases h : IsUnit c <;> simp [respond,response2,h,response]

noncomputable def combine2 (e : ℕ) (c : ZMod n) (v : Fin 2 → U n) :=
  recoverShare e c 0 1 (v 0,1) (v 1,1)

theorem correct (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) (he : e.Coprime ((p-1)*(q-1)))
    (hn : n=p*q) (x : ZMod n) (u : ℤ) :
    combine2 e (x^e) (fun i => response2 (x^e) (key (inverseExp p q e) u i)) = x := by
  classical
  obtain ⟨hd,hh⟩ := key_law p q e hp hq hpq he hn
  have hc := (recover_all p q e hp hq hn hd (x^e) u 0 0 1 (by decide)).trans (hh x)
  by_cases hu : IsUnit (x^e) <;>
    simpa [combine2,recoverShare,response2,respond,hu,key,keys,combine,response] using hc

def Reply (n : ℕ) (Ct : Type) {Msg : Type} : Query Msg → Type
  | .inl _ => ZMod n × Ct
  | .inr _ => (ZMod n × Ct) × (Fin 2 → U n)

abbrev Adv (n : ℕ) (Msg Ct : Type) := ℤ → ProbOracleComp (Reply n Ct (Msg := Msg)) Bool

def project : (z : Query Msg) → ProbOracleComp (ThresholdRSAThreeResidues.Reply n Ct (Msg := Msg)) (Reply n Ct z)
  | .inl z => ProbOracleComp.query (spec := ThresholdRSAThreeResidues.Reply n Ct (Msg := Msg)) (Sum.inl z)
  | .inr m => (fun t => (t.1,fun i : Fin 2 => (t.2 i.castSucc).1)) <$>
      (ProbOracleComp.query (Sum.inr m) : ProbOracleComp (ThresholdRSAThreeResidues.Reply n Ct (Msg := Msg)) _)

def lift (A : Adv n Msg Ct) : ThresholdRSAThreeResidues.AType n Msg Ct :=
  fun k => ProbOracleComp.simulate project (A k.1)

noncomputable def real (i : Fin 2) (e d : ℕ) (body : ZMod n → Msg → ProbComp Ct) (A : Adv n Msg Ct) :=
  ThresholdRSAThreeResidues.realGame i.castSucc e d body (lift A)

noncomputable def ordinary (i : Fin 2) (e : ℕ) (body : ZMod n → Msg → ProbComp Ct) (A : Adv n Msg Ct) :=
  ThresholdRSAThreeResidues.reducedGame i.castSucc e body (lift A)

theorem cpa (p q e : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p≠q) (he : e.Coprime ((p-1)*(q-1)))
    (hn : n=p*q) (i : Fin 2) (body : ZMod n → Msg → ProbComp Ct) (A : Adv n Msg Ct) (b : Bool) :
    |real i e (inverseExp p q e) body A b - ordinary i e body A b| ≤ (inverseExp p q e:ℝ)/n^2 :=
  ThresholdRSAThreeResidues.bit_error i.castSucc e _ body (key_law p q e hp hq hpq he hn).2 (lift A) b

end Foundations.ThresholdRSATwoFull
