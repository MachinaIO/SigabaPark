import Definitions.Def_Foundations_SigmaActiveWholeWI

/-! # One-challenge fixed-tape evaluation of the impersonation suffix
The original verifier challenge is used at most once. The state records the raw
commitment, challenge and first well-formed finishing response. -/
namespace Foundations.SigmaActiveFrozen
open SigabaNeo Cslib Turing SigmaNativeFinalResume
abbrev W := List Bool

noncomputable def next {C : Type} (enc : C → W) (check : W → C → W → Bool) (c : C) (q : Fin 5 × W)
    (s : Session C) : W × Session C :=
  if q.1=3 ∧ s.opened.isNone then
    (encodeTuple [unary 0,enc c],{s with opened:=some (q.2,c)})
  else if q.1=4 ∧ s.response.isNone then
    match s.opened,SchnorrID.finZ q.2 with
    | some (t,e),some z => (encBit (check t e z),{s with response:=some z})
    | _,_ => ([],s)
  else ([],s)

def asked {C : Type} (q : Fin 5 × W) (s : Session C) := if q.1=3 ∧ s.opened.isNone then [q.2] else []
def log {C : Type} (s : Session C) : List W := s.opened.toList.map Prod.fst

theorem history {C : Type} (enc : C → W) (check : W → C → W → Bool) (c : C)
    (q : Fin 5 × W) (s : Session C) : log s ++ asked q s = log (next enc check c q s).2 := by
  obtain ⟨op,w⟩ := q
  obtain ⟨opn,r⟩ := s
  by_cases a : op=3 <;> by_cases b : op=4 <;> cases opn <;> cases r <;>
    cases z : SchnorrID.finZ w <;> simp [next,asked,log,a,b,z]

theorem one {C : Type} (enc : C → W) (check : W → C → W → Bool) (c : C)
    (q : Fin 5 × W) (s : Session C) (answers : List C) (same : ∀ x∈answers,x=c) :
    OracleComp.runWithAnswers c ((handle enc check q).run s) answers =
      (next enc check c q s,asked q s) := by
  have head : answers.headD c=c := by cases answers <;> simp_all
  change OracleComp.runWithAnswers c (handle enc check q s) answers=_
  unfold handle next asked
  split
  · simp [OracleComp.runWithAnswers_query_bind,show answers.head?.getD c=c by simpa using head]
  · split
    · cases hs : s.opened <;> cases hz : SchnorrID.finZ q.2 <;> simp [hs,hz]
    · rfl

noncomputable def execute {C X : Type} (enc : C → W) (check : W → C → W → Bool) (c : C)
    (P : OracleComp Raw X) (s : Session C) :=
  (OracleComp.interpret (m:=StateM (Session C)) (fun q => fun t => next enc check c q t) P).run s

theorem outcome {C X : Type} (enc : C → W) (check : W → C → W → Bool) (c : C)
    (P : OracleComp Raw X) (s : Session C) (ans : List C) (same : ∀ x∈ans,x=c) :
    let v := OracleComp.runWithAnswers c ((OracleComp.interpret (handle enc check) P).run s) ans
    v.1=execute enc check c P s ∧ log s++v.2=log v.1.2 := by
  induction P using OracleComp.induction generalizing s ans with
  | pure x => exact ⟨rfl,List.append_nil _⟩
  | query_bind q k ih =>
    simp only [OracleComp.interpret_bind,OracleComp.interpret_query,StateT.run_bind,
      OracleComp.runWithAnswers_bind,one enc check c q s ans same]
    let v := next enc check c q s
    let rest := ans.drop (asked q s).length
    have h := ih v.1 v.2 rest (fun a ha => same a (List.mem_of_mem_drop ha))
    exact ⟨h.1,by rw [←List.append_assoc,history enc check c q s];exact h.2⟩

theorem replay {C : Type} (A : Machine 5) (s : Saved A) (enc : C → W) (check : W → C → W → Bool) (c : C) :
    let r := play A s enc check c
    r.1=execute enc check c (A.machine.runFromCoins ask s.bits s.cfg) {} ∧
      r.2.head?=r.1.2.opened.map Prod.fst := by
  have h := outcome enc check c (A.machine.runFromCoins ask s.bits s.cfg) {} [c] (by simp)
  refine ⟨h.1,?_⟩
  have eq : (play A s enc check c).2=log (play A s enc check c).1.2 := h.2
  rw [eq,log]
  cases (play A s enc check c).1.2.opened <;> rfl
end Foundations.SigmaActiveFrozen
