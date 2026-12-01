import Definitions.Def_Foundations_IDNativeReplay
import Definitions.Def_Foundations_SigmaImpersonation

/-! Final impersonation from a suspended five-channel source configuration.
Only verifier-open can consume the public challenge. Replies after begin to
private-prover requests are empty. The first well-formed verifier finish
records its answer and returns the verifier decision to the running machine. -/
namespace Foundations.SigmaNativeFinalResume
open SigabaNeo Cslib Turing IDNamedFork SigmaImpersonation
variable {C T Z : Type}
structure Saved (A : Machine 5) where
  input : W
  cfg : MultiTapeMachine.Config A.tapes Bool (Fin A.states) (Fin 5) input
  bits : W
structure Session (C : Type) where
  opened : Option (W × C) := none
  response : Option W := none
abbrev Raw := fun _ : Fin 5 × W => W
def ask (o : Fin 5) (w : W) : OracleComp Raw W := OracleComp.query (o,w)
noncomputable def handle (enc : C → W) (check : W → C → W → Bool) (q : Fin 5 × W) :
    StateT (Session C) (OracleComp (fun _ : W => C)) W := fun s => do
  if q.1=3 ∧ s.opened.isNone then
    let c ← OracleComp.query q.2
    return (encodeTuple [unary 0,enc c],{s with opened:=some (q.2,c)})
  if q.1=4 ∧ s.response.isNone then
    match s.opened,SchnorrID.finZ q.2 with
    | some (t,c),some z => return (encBit (check t c z),{s with response:=some z})
    | _,_ => return ([],s)
  return ([],s)
noncomputable def program (A : Machine 5) (s : Saved A) (enc : C → W) (check : W → C → W → Bool) :=
  (OracleComp.interpret (handle enc check) (A.machine.runFromCoins ask s.bits s.cfg)).run {}
noncomputable def play (A : Machine 5) (s : Saved A) (enc : C → W) (check : W → C → W → Bool) (c : C) :=
  OracleComp.runWithAnswers c (program A s enc check) [c]
theorem first (A : Machine 5) (s : Saved A) (enc : C → W) (check : W → C → W → Bool) (c d : C) :
    (play A s enc check c).2.head?=(play A s enc check d).2.head? := by
  let u := program A s enc check
  have any {α : Type} (v : OracleComp (fun _ : W => C) α) (a b : C) :
      (OracleComp.runWithAnswers a v [a]).2.head?=(OracleComp.runWithAnswers b v [b]).2.head? := by
    induction v using OracleComp.induction with
    | pure x => rfl
    | query_bind q k ih => simp [OracleComp.runWithAnswers_query_bind]
  exact any u c d
structure Codec (C T Z : Type) where
  enc : C → W
  commit : W → Option T
  response : W → Option Z
  t0 : T
  z0 : Z
  c0 : C
noncomputable def adapter {Y S : Type} (A : Machine 5) (resume : S → Y → Saved A)
    (codec : Codec C T Z) (verify : Y → W → C → W → Bool) : Adversary C Y T Z S 1 where
  commit s y _ _ := (((play A (resume s y) codec.enc (verify y) codec.c0).2.head?).bind codec.commit).getD codec.t0
  finish s y v :=
    let r := play A (resume s y) codec.enc (verify y) (v 0)
    let t := r.2.head?.bind codec.commit
    let z := r.1.2.response.bind codec.response
    (t.isSome && z.isSome,0,z.getD codec.z0)
theorem observation {Y S X : Type} (P : SigmaCompose.Protocol C X Y T Z) (A : Machine 5)
    (resume : S → Y → Saved A) (codec : Codec C T Z) (verify : Y → W → C → W → Bool)
    (y : Y) (s : S) (c : C) :
    let r := play A (resume s y) codec.enc (verify y) c
    let t := r.2.head?.bind codec.commit
    let z := r.1.2.response.bind codec.response
    (SigmaImpersonation.run P (adapter A resume codec verify) (y,s) (fun _ => c)).1=some 0 ↔
      t.isSome ∧ z.isSome ∧ P.accept y (t.getD codec.t0) c (z.getD codec.z0) := by
  classical
  let a := adapter A resume codec verify
  let h : Fin 1 → C := fun _ => c
  let z := a.finish s y h
  let t := a.commit s y z.2.1 (priorChallenges h z.2.1)
  have rule : (SigmaImpersonation.run P a (y,s) h).1=some 0 ↔
      z.1=true ∧ P.accept y t c z.2.2 := by
    unfold SigmaImpersonation.run
    dsimp only
    by_cases yes : z.1=true ∧ P.accept y t c z.2.2
    · rw [if_pos yes]
      exact ⟨fun _ => yes,fun _ => congrArg some (Subsingleton.elim z.2.1 (0:Fin 1))⟩
    · rw [if_neg yes]
      simp [yes]
  apply rule.trans
  dsimp only [z,t,a,h,adapter]
  rw [first A (resume s y) codec.enc (verify y) codec.c0 c]
  simp [and_assoc]
end Foundations.SigmaNativeFinalResume
