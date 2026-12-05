import Definitions.Def_Foundations_RevocationTreeCipherCall
import Definitions.Def_Foundations_MachineLoop

/-!
# Batched randomized wrapping on one re-entrant machine
A queue initially holds the framed arguments of the node-cipher calls, then an
unchanged suffix. Each round runs the same cipher machine on the first frame
and rotates its result to the end. After exactly as many rounds as arguments,
the suffix precedes the results in their original order. -/

namespace Foundations.RevocationTree.Batch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM Iterate

theorem encode_append (xs ys : List Word) :
    encodeTuple (xs++ys) = encodeTuple xs ++ encodeTuple ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeTuple_cons,ih,List.append_assoc]

def rotateP (N : ℕ) : Prog 42 := ElGamalM.rdN 1 0 39 (N+1) ⨾ mvL 41 0 N ⨾ frmL 41 N [1]
noncomputable def rotate (N : ℕ) : Machine := pM (rotateP N) N

theorem flags (N : ℕ) : (rotateP N).LoopFree ∧ (rotateP N).CoinFree := by
  refine ⟨⟨ElGamalM.lf_rdN ..,lf_mvL ..,lf_frmL ..⟩,?_⟩
  have a := ElGamalM.cf_rdN (1 : Fin 42) 0 39 (N+1)
  have b := cf_mvL (41 : Fin 42) 0 N
  have c := cf_frmL (41 : Fin 42) N [1]
  simp only [Prog.CoinFree] at *
  simp [rotateP,Prog.coinFreeB, *]

theorem rotate_run (N : ℕ) (v r : Word) (hn : (MultiTapeTM.frame v ++ r).length ≤ N) :
    (rotate N).run (MultiTapeTM.frame v ++ r) = PMF.pure (r ++ MultiTapeTM.frame v) := by
  have hv := hn
  simp only [List.length_append,length_frame] at hv
  rw [rotate,run_pM _ (flags N).1 (flags N).2 _ _ hn,rotateP,run_seq,
    ElGamalM.run_rdN (by decide) (by decide) (by decide) v r (N+1) _ (by simp [inputStore])
      (by simp [inputStore]) (by omega),run_seq,run_mvL (by decide : (41 : Fin 42) ≠ 0),
    run_frmL 41 N [1] _ (by decide) (by decide) (by simp [inputStore,Function.update_apply];omega)]
  simp [inputStore,Function.update_apply,List.take_of_length_le (by omega : r.length ≤ N),encodeTuple_single]

theorem rotate_cost (N : ℕ) : (rotate N).cost ≤ KM*(16*N+20)^2 := by
  apply (cost_pM_le _ (flags N).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [rotateP,pcount,ElGamalM.pcount_rdN,pcount_mvL,pcount_frmL]
  omega

noncomputable def allCalls (M : Machine) : List Word → PMF (List Word)
  | [] => PMF.pure []
  | x :: xs => (M.run x).bind fun w => (allCalls M xs).map (w :: ·)

noncomputable def round (M : Machine) (z : Word) : PMF Word :=
  let xs := Glue.decL z
  (M.run (xs.headD [])).map fun w => encodeTuple (xs.tail ++ [w])

theorem rounds (M : Machine) (xs tail : List Word) :
    kpow (round M) xs.length (encodeTuple (xs++tail)) =
      (allCalls M xs).map fun vs => encodeTuple (tail++vs) := by
  induction xs generalizing tail with
  | nil => simp [kpow,allCalls,PMF.pure_map]
  | cons x xs ih =>
    simp only [List.length_cons,kpow,List.cons_append,round,Glue.decL_encodeTuple,List.headD_cons,
      List.tail_cons,List.append_assoc,PMF.bind_map,allCalls,PMF.map_bind,PMF.map_comp,
      Function.comp_apply]
    congr 1
    funext w
    simpa [round,Function.comp_def,List.append_assoc] using ih (tail++[w])

def capacity (F K : ℕ) := K*(2*F+1)

/-- The compiled loop is clocked uniformly for every possible string of results. -/
noncomputable def machine (M Q : Machine) (F K tailCount : ℕ) : Machine :=
  let N := capacity F (K+tailCount)
  MLoop.loopMachine M (rotate N) Q N K

theorem run_machine (M Q : Machine) (F : ℕ) (xs tail : List Word)
    (hF : M.time ≤ F) (hall : ∀ v ∈ xs++tail, v.length ≤ F) :
    (machine M Q F xs.length tail.length).run (encodeTuple (xs++tail)) =
      (allCalls M xs).bind fun vs => Q.run (encodeTuple (tail++vs)) := by
  let K := xs.length + tail.length
  let N := capacity F K
  let Inv (j : ℕ) (y : Word) := ∃ vs : List Word, y = encodeTuple vs ∧ vs.length = K ∧
    j ≤ K ∧ ∀ v ∈ vs, v.length ≤ F
  have rotate_step (v : Word) (vs : List Word) (hlen : (v::vs).length = K)
      (hw : ∀ x ∈ vs, x.length ≤ F) (w : Word) (hwl : w.length ≤ F) :
      (rotate N).run (MultiTapeTM.frame w ++ encodeTuple vs) =
        PMF.pure (encodeTuple (vs++[w])) := by
    rw [rotate_run,encode_append,encodeTuple_single]
    change (encodeTuple (w::vs)).length ≤ N
    have := Glue.length_encodeTuple_le (w::vs) F (by simpa using And.intro hwl hw)
    simpa [N,capacity,← hlen] using this
  have hround (j : ℕ) (y : Word) (hy : Inv (j+1) y) : ∃ v rest, y = MultiTapeTM.frame v ++ rest ∧
      ((M.run v).bind fun w => (rotate N).run (MultiTapeTM.frame w ++ rest)) = round M y := by
    obtain ⟨vs,rfl,hl,hj,hw⟩ := hy
    cases vs with
    | nil => simp at hl; omega
    | cons v vs =>
      refine ⟨v,encodeTuple vs,encodeTuple_cons ..,?_⟩
      simp only [round,Glue.decL_encodeTuple,List.headD_cons,List.tail_cons,← PMF.bind_pure_comp]
      apply Probability.PMF.bind_congr_on_support
      intro w hwr
      exact rotate_step v vs hl (fun x hx => hw x (.tail _ hx)) w
        ((ElGamalM.length_le_time_of_mem M _ _ hwr).trans hF)
  have hinv (j : ℕ) (y : Word) (hy : Inv (j+1) y) (z : Word) (hz : z ∈ (round M y).support) :
      Inv j z := by
    obtain ⟨vs,rfl,hl,hj,hw⟩ := hy
    cases vs with
    | nil => simp at hl; omega
    | cons v vs =>
      simp only [round,Glue.decL_encodeTuple,List.headD_cons,List.tail_cons] at hz
      obtain ⟨w,hwr,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      refine ⟨vs++[w],rfl,by simpa using hl,by omega,?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hw x (.tail _ hx)
      · obtain rfl : x = w := by simpa using hx
        exact (ElGamalM.length_le_time_of_mem M _ _ hwr).trans hF
  have start : Inv xs.length (encodeTuple (xs++tail)) :=
    ⟨_,rfl,List.length_append ..,Nat.le_add_right ..,hall⟩
  have size := Glue.length_encodeTuple_le (xs++tail) F hall
  rw [machine,MLoop.run_loopMachine (round M) Inv hround hinv N xs.length _ start
    (by simpa [N,capacity,K] using size), rounds,PMF.bind_map]
  rfl

theorem machine_cost (M Q : Machine) (F K t : ℕ) :
    (machine M Q F K t).cost ≤
      MLoop.loopC (rotate (capacity F (K+t))) Q (capacity F (K+t)) K * M.cost^6 :=
  MLoop.cost_loopMachine_le_pow .. 

end Foundations.RevocationTree.Batch
