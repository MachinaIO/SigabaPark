import Definitions.Def_Foundations_DistinctECBProgram
import CslibFrontier.Languages.Probabilistic.BitString

namespace Foundations.MultiKeyChallenge
open Cslib SigabaNeo

abbrev Word := List Bool
abbrev Query := Fin 1 × Word
abbrev Program := DistinctECB.Game.Program

noncomputable def pair (p : Cipher.Params) (q : Query) : Option (Word × Word) :=
  match decodeArgs 2 q.2 with
  | some [x,y] => if Cipher.IsMsg p x ∧ Cipher.IsMsg p y ∧ x.length = y.length then some (x,y) else none
  | _ => none

def msg (b : Bool) (xy : Word × Word) := if b then xy.2 else xy.1

noncomputable def once (p : Cipher.Params) (answer : Word → PMF Word) (b : Bool) :
    Query → StateT Bool PMF Word := fun q used =>
  if used then PMF.pure ([],true) else
    match pair p q with
    | none => PMF.pure ([],false)
    | some xy => (answer (msg b xy)).map (·,true)

theorem once_enc (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (k : Word) :
    once p (Cipher.enc p I k) b = Cipher.ssOracle p I b k := by
  funext q used
  cases used
  · rcases h : decodeArgs 2 q.2 with _ | ⟨_ | ⟨x,_ | ⟨y,_ | ⟨a,as⟩⟩⟩⟩ <;>
      simp only [once,Cipher.ssOracle,pair,h,Bool.false_eq_true,ite_false] <;> try rfl
    by_cases hv : Cipher.IsMsg p x ∧ Cipher.IsMsg p y ∧ x.length = y.length <;> simp [hv,msg]
  · simp [once,Cipher.ssOracle]

theorem resample {α : Type} (p : Cipher.Params) (I : Impl Cipher.sig) (b : Bool) (P : Program α) :
    (uniformWord p.keyLen).bind (fun k => ProbOracleComp.runWith (Cipher.ssOracle p I b k) P false) =
      ProbOracleComp.runWith (once p (Cipher.cipherLaw p I) b) P false := by
  let O := fun (d : Bool) (k : Word) => once p (if d then Cipher.cipherLaw p I else Cipher.enc p I k) b
  have hh := OneShot.bind_runWith_oneShot (uniformWord p.keyLen) O
    (fun d k q => by simp [O,once]) (P := P) (hfresh := by
      intro q
      cases h : pair p q with
      | none => exact Or.inl fun d k => by simp [O,once,h]
      | some xy =>
        refine Or.inr ⟨fun d k => (if d then Cipher.cipherLaw p I else Cipher.enc p I k) (msg b xy),
          fun d k => by simp [O,once,h],?_⟩
        simp [Cipher.cipherLaw])
  simpa only [O,Bool.false_eq_true,ite_false,ite_true,once_enc,PMF.bind_const] using hh

/-- Sample a key and run the actual supplied encryption machine with its private coins. -/
noncomputable def draw (p : Cipher.Params) (I : Impl Cipher.sig) (m : Word) : ProbComp Word := do
  let k ← BitString.sampleList p.keyLen
  let M := I.machine Cipher.Alg.enc
  let y ← M.machine.run (ProbComp.uniform Bool) (fun o => o.elim0) M.time (encodeTuple [Cipher.paramsWord p,k,m])
  return (decodeTuple (Cipher.sig Cipher.Alg.enc).outputs.length y).getD 0 []

theorem draw_law (p : Cipher.Params) (I : Impl Cipher.sig) (m : Word) :
    ProbComp.eval (draw p I m) = Cipher.cipherLaw p I m := by
  unfold draw Cipher.cipherLaw
  rw [ProbComp.eval_bind,BitString.eval_sampleList]
  apply congrArg _
  funext k
  rw [ProbComp.eval_bind]
  simp only [ProbComp.eval_pure]
  simp only [Cipher.enc,out1,Impl.run,PMF.map_comp,← PMF.bind_pure_comp,PMF.bind_bind,PMF.pure_bind,Function.comp_def]
  rfl

/-- Position j changes from a right encryption to a left encryption when
passing from hybrid j to hybrid j+1. The public cap counts all submissions. -/
noncomputable def oracle (p : Cipher.Params) (I : Impl Cipher.sig) (Q cut : ℕ) :
    Query → StateT ℕ PMF Word := fun q i =>
  if i < Q then
    match pair p q with
    | none => PMF.pure ([],i+1)
    | some xy => (Cipher.cipherLaw p I (msg (decide (cut ≤ i)) xy)).map (·,i+1)
  else PMF.pure ([],i)

noncomputable def game (p : Cipher.Params) (I : Impl Cipher.sig) (Q cut : ℕ) (A : Machine 1) :=
  A.runWith (oracle p I Q cut) (Cipher.paramsWord p) 0

end Foundations.MultiKeyChallenge
