import Definitions.Def_Foundations_IDChallengePort
import Definitions.Def_Foundations_IDNominate

/-! # Resuming all four identification channels after an optional challenge
Every source request consumes one position of the presampled transcript
stream. Only a fresh commitment appends a chronological commitment/challenge
pair. The state records that pair even if the slot is closed later. -/
namespace Foundations.IDSessionResume
open SigabaNeo Cslib IDNamedFork IDNormalSlot IDNormalHost
abbrev State (r h : ℕ) := (S r h × List W) × List (W × C h)
def initial (r h : ℕ) (ts : List W) : State r h := ((empty r h,ts),[])
noncomputable def next {r h : ℕ} (good : W → W → W → Prop) (o : Fin 4) (q : W)
    (s : State r h) (c : C h) : W × State r h :=
  let ((⟨active,slots⟩,ts),log) := s
  let keep := fun (a : W) (b : Bool) => (a,((b,slots),ts.tail),log)
  if o=0 then keep (if active then [] else ts.headD []) active
  else if o=1 then keep [] true
  else if active then
    match IDRepeatedHost.readSlot (r:=r) q with
    | none => keep [] true
    | some (j,w) =>
      if o=2 then
        match slots j with
        | .unused => let a := openReply w c
                     (a.1,((true,Function.update slots j a.2),ts.tail),log++[(w,c)])
        | _ => keep [] true
      else let a := finish good (slots j) w
           (a.1,((true,Function.update slots j a.2),ts.tail),log)
  else keep [] false
noncomputable def step {r h : ℕ} (good : W → W → W → Prop) (q : Fin 4 × W) (s : State r h) :
    OracleComp (IDSingleChallenge.Challenges h) (W × State r h) :=
  match IDChallengePort.request q.1 q.2 s.1.1.1 s.1.1.2 with
  | none => pure (next good q.1 q.2 s (fun _ => false))
  | some w => (fun c => next good q.1 q.2 s c) <$> OracleComp.query w
def record {h : ℕ} (w : W) (log : List (W × C h)) : OracleComp (IDSingleChallenge.Challenges h) (C h × List (W × C h)) :=
  (fun c => (c,log++[(w,c)])) <$> OracleComp.query w
def arrange {X Y Z : Type} (a : (X × Y) × Z) := (a.1.1,(a.1.2,a.2))
theorem one {r h : ℕ} (good : W → W → W → Prop) (q : Fin 4 × W) (s : State r h) :
    step good q s = arrange <$> ((OracleComp.interpret (m:=StateT _ (OracleComp _)) record
      (IDSingleChallenge.lowerStep good q s.1)).run s.2) := by
  obtain ⟨⟨⟨b,ss⟩,ts⟩,log⟩ := s
  obtain ⟨o,q⟩ := q
  unfold step IDChallengePort.request IDRequestRoute.target next IDSingleChallenge.lowerStep
  simp only [OracleComp.withSampleList,IDNormalQueries.step]
  by_cases a : o=0
  · subst o;cases b <;> simp [OracleComp.interpret_pure,IDSingleChallenge.choose,OracleComp.interpret_bind,
      OracleComp.interpret_query,StateT.run_bind,arrange] <;> rfl
  by_cases a1 : o=1
  · subst o;cases b <;> simp [OracleComp.interpret_pure,arrange]
  simp only [if_neg a,if_neg a1]
  cases b with
  | false => by_cases o2 : o=2 <;> simp [o2,OracleComp.interpret_pure,arrange]
  | true =>
    cases e : IDRepeatedHost.readSlot (r:=r) q with
    | none => by_cases o2 : o=2 <;> simp [o2,e,OracleComp.interpret_pure,arrange]
    | some a =>
      obtain ⟨i,w⟩ := a
      by_cases o2 : o=2
      · cases k : ss i <;> simp [o2,e,k,OracleComp.interpret_pure,OracleComp.interpret_bind,
          OracleComp.interpret_query,IDSingleChallenge.choose,StateT.run_bind,record,arrange,openReply,
          Function.comp_def] <;> rfl
      · simp [o2,e,OracleComp.interpret_pure,arrange]
end Foundations.IDSessionResume
