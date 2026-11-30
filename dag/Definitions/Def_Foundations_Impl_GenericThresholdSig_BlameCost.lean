import Definitions.Def_Foundations_Impl_GenericThresholdSig_BlameLoop

/-! # Blame-set equality and uniform cost of the signature checking loop -/
namespace Foundations.GenericThresholdSig.BlameTape
open SigabaNeo GGMHM MerkleBounds
open GenericThresholdSig.MapTape

theorem run_bad (b : Signature.Params) (S : Impl Signature.sig) (n : ℕ) (pk m : Word)
    (J : Finset ℕ) (ws : List Word) (L : ℕ) (hlen : J.card = ws.length)
    (hl : (encodeTuple (jobs b n pk m ((J.sort (· ≤ ·)).zip ws))).length ≤ L) :
    (machine S L J.card).run (encodeTuple (jobs b n pk m ((J.sort (· ≤ ·)).zip ws))) =
      PMF.pure (encFinset (bad b S n pk m J ws)) := by
  classical
  let P := (J.sort (· ≤ ·)).zip ws
  let F := P.filter (fun jw => ¬ ok b S (Threshold.share n pk jw.1) m jw.2)
  have hsort : (J.sort (· ≤ ·)).length = ws.length := by simpa using hlen
  have hlp : P.length = J.card := by simp [P,List.length_zip,hlen]
  have hp : P.map Prod.fst = J.sort (· ≤ ·) := List.map_fst_zip hsort.le
  have hsub : (F.map Prod.fst).Sublist (J.sort (· ≤ ·)) :=
    hp ▸ (List.filter_sublist (l:=P)).map Prod.fst
  have hf : (F.map Prod.fst).toFinset = bad b S n pk m J ws := by ext k; simp [F,P,bad]
  have ho : (bad b S n pk m J ws).sort (· ≤ ·) = F.map Prod.fst := by
    rw [← hf,List.toFinset_sort _ (List.Nodup.sublist hsub (Finset.sort_nodup ..))]
    exact (Finset.pairwise_sort ..).sublist hsub
  rw [← hlp]
  refine (machine_run b S n pk m P L hl).trans ?_
  simp [encFinset,ho,F,P,List.map_map,Function.comp_def]

variable {ι : Type} {z : ι → ℕ}
private abbrev ck := KM + 6*3^42*65*241

theorem map_cost {M Q : ι → Machine} {L n : ι → ℕ}
    (hm : Poly z (fun i => (M i).cost)) (hq : Poly z (fun i => (Q i).cost))
    (hl : Poly z L) (hn : Poly z n) :
    Poly z (fun i => (MapTape.applyAll (M i) (Q i) (L i) (n i)).cost) := by
  have ht := hm.of_le (fun i => MLoop.time_le_cost (M i))
  have hB := hl.add (hn.mul (((const 2).mul ht).add (const 1)))
  have hr := ((const ck).mul ((hB.add ((const 20).mul (ht.add (const 1)))).pow 2)).of_le
    (fun i => MapTape.move_cost (M i).time (MapTape.budget (M i) (L i) (n i)))
  have scale := (((hl.add hn).add hr).add hq).add (const 1)
  apply (((const KL).mul (scale.pow 8)).mul (hm.pow 6)).of_le
  intro i
  exact (MLoop.cost_loopMachine_le_pow ..).trans (Nat.mul_le_mul_right _ (loopC_le ..))

theorem concat_cost (B n : ℕ) :
    (concatM B n).cost ≤ ck * (20*(n+1)*(B+1))^2 := by
  apply (GlueP.cost_boundedM_le _ (concat_shape B n).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := concat_count B n
  nlinarith

theorem machine_uniform : ∃ K d : ℕ, ∀ (S : Impl Signature.sig) (L t : ℕ),
    (machine S L t).cost ≤ K * (Signature.cost S + L+t+1)^d := by
  let I := Impl Signature.sig × ℕ × ℕ
  let z := fun i : I => Signature.cost i.1+i.2.1+i.2.2
  have v : Poly z (fun i : I => (i.1.machine Signature.Alg.verify).cost) :=
    linear (by intro; dsimp [z,Signature.cost,Machine.cost]; omega)
  have l : Poly z (fun i : I => i.2.1) := linear (by intro; dsimp [z]; omega)
  have n : Poly z (fun i : I => i.2.2) := linear (by intro; dsimp [z]; omega)
  have t := v.of_le (fun i => MLoop.time_le_cost (i.1.machine Signature.Alg.verify))
  have carry := ((((const 4).mul l).add (const 15921400)).mul v).of_le
    (fun i => Carry.cost_onFirst_le (i.1.machine Signature.Alg.verify) i.2.1)
  have r := ((const ck).mul ((l.add ((const 40).mul (t.add (const 1)))).pow 2)).of_le
    (fun i => result_cost (i.1.machine Signature.Alg.verify).time i.2.1)
  have m := KeyGenTape.seqCost carry r
  have q := ((const ck).mul ((((const 20).mul (n.add (const 1))).mul (l.add (const 1))).pow 2)).of_le
    (fun i => concat_cost i.2.1 i.2.2)
  obtain ⟨K,d,h⟩ := map_cost (M:=fun i : I => checkM i.1 i.2.1) m q l n
  exact ⟨K,d,fun S L t => h (S,L,t)⟩

end Foundations.GenericThresholdSig.BlameTape
