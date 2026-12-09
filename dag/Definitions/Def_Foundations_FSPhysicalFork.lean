import Definitions.Def_Foundations_FSForkStart
import Definitions.Def_Foundations_FSForkEnd
import Definitions.Def_Foundations_FSPacketBudgets

/-! # Exact uniform ROM forking tape for a serialized named replay pass
A single compiled machine samples the two challenge vectors, executes the same
supplied guest twice with the same saved state, and checks the index and challenge.
Its output has exactly the Bellare–Neven fork distribution for every guest
satisfying the deterministic one-pass interface. -/
namespace Foundations.FSPhysicalFork
open SigabaNeo Cslib ROM Probability FSChallengeSplice
abbrev V (r ℓ : ℕ) := Fin r → BitString ℓ
abbrev Row (r : ℕ) := Option (Fin r) × Word
def chal {r ℓ : ℕ} (a : V r ℓ) (j : Option (Fin r)) := j.elim [] (fun i => List.ofFn (a i))
def encode {r ℓ : ℕ} (a : V r ℓ) (x : Row r) := FSForkEnd.held x.1 (chal a x.1) x.2
def extracted {r : ℕ} : Option (Fin r × Word × Word) → Word
  | none => []
  | some (i,x,y) => encodeTuple [FSForkController.index (some i),x,y]
noncomputable def room (n r ℓ : ℕ) (M : Machine) := 128*(n+r*ℓ+M.time+1)
noncomputable def body (r ℓ B : ℕ) (M : Machine) := (Carry.onFirst M B).andThenLin
  ((FSForkController.machine r ℓ B).M.andThenLin ((Carry.onFirst M B).andThenLin (FSForkEnd.machine B)))
noncomputable def machine (n r ℓ : ℕ) (M : Machine) := (FSForkStart.machine n (r*ℓ)).andThenLin (body r ℓ (room n r ℓ M) M)
private theorem pass (M : Machine) (B : ℕ) (arg ans : Word) (tail : List Word) (h : M.run arg=PMF.pure ans)
    (fit : (encodeTuple (arg::tail)).length≤B) :
    (Carry.onFirst M B).run (encodeTuple (arg::tail))=PMF.pure (encodeTuple (ans::tail)) := by
  simp only [SigabaNeo.Tape.Prog.encodeTuple_cons] at fit ⊢
  rw [Carry.run_onFirst _ _ _ _ fit,h,PMF.pure_map]
variable {r ℓ : ℕ} (M : Machine) (alg : Word → V r ℓ → Row r)
def Ready (s : Word) := ∀ a,M.run (encodeTuple [s,pack a])=PMF.pure (encode a (alg s a))
private theorem pair (n : ℕ) (s : Word) (hs : s.length≤n) (ready : Ready M alg s) (a b : V r ℓ) :
    let x := alg s a
    let u := x.1.elim b (fun i => Forking.splice i a b)
    let y := alg s u
    (body r ℓ (room n r ℓ M) M).run (FSForkStart.out s (pack a) (pack b))=
      PMF.pure (FSForkEnd.indexOut x.1 y.1 (chal a x.1) (chal u y.1) x.2 y.2) := by
  intro x u y
  have bound (v : V r ℓ) : (encode v (alg s v)).length≤M.time :=
    ElGamalM.length_le_time_of_mem M _ _ (by rw [ready v];simp)
  have la := length a;have lb := length b;have lu := length u
  have lx : (encode a x).length≤M.time := bound a
  have ly : (encode u y).length≤M.time := bound u
  let B := room n r ℓ M
  have first := pass M B _ _ [s,pack a,pack b] (ready a) (by
    simp [B,room,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,la,lb];omega)
  have fit : (encodeTuple [encode a x,s,pack a,pack b]).length≤B := by
    simp [B,room,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,la,lb];omega
  have splice := FSForkController.run B x.1 (encodeTuple [[x.1.isSome],chal a x.1,x.2]) s a b fit
  have second := pass M B _ _ [encode a x,pack a,pack b] (ready u) (by
    simp [B,room,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,la,lb,lu];omega)
  have endFit : (encodeTuple [encode u y,encode a x,pack a,pack b]).length≤B := by
    simp [B,room,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,la,lb];omega
  change (body r ℓ B M).run (encodeTuple [encodeTuple [s,pack a],s,pack a,pack b])=_
  rw [body,Machine.run_andThenLin,first,PMF.pure_bind,Machine.run_andThenLin]
  change ((FSForkController.machine r ℓ B).M.run (encodeTuple [encode a x,s,pack a,pack b])).bind _=_
  rw [show (FSForkController.machine r ℓ B).M.run (encodeTuple [encode a x,s,pack a,pack b])=
    PMF.pure (encodeTuple [encodeTuple [s,pack u],encode a x,pack a,pack b]) from splice,PMF.pure_bind,Machine.run_andThenLin,
    second,PMF.pure_bind]
  exact FSForkEnd.law _ _ _ _ _ _ _ _ _ endFit
theorem law (n : ℕ) (s : Word) (hs : s.length≤n) (ready : Ready M alg s) :
    (machine n r ℓ M).run (encodeTuple [s])=(Forking.fork (PMF.pure s) alg).map extracted := by
  rw [machine,Machine.run_andThenLin,FSForkStart.law _ _ _ _ hs]
  simp only [Forking.fork,Probability.PMF.monad_bind_eq_bind,Probability.PMF.monad_pure_eq_pure,PMF.pure_bind,
    PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.pure_map,Function.comp_def]
  apply congrArg (PMF.bind _);funext a
  apply congrArg (PMF.bind _);funext b
  rw [pair M alg n s hs ready a b]
  cases e : (alg s a).1 with
  | none => simp [FSForkEnd.indexOut,e,extracted]
  | some j =>
    by_cases same : (alg s (Forking.splice j a b)).1=some j <;>
      simp [e,same,FSForkEnd.indexOut,chal,extracted,Forking.splice] at *
    split_ifs <;> simp_all
end Foundations.FSPhysicalFork
