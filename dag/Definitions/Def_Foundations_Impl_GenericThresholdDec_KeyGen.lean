import Definitions.Def_Foundations_Impl_GenericThresholdSig_KeyGen
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # Uniform-cost key generation for generic threshold signatures and decryption -/
namespace Foundations.GenericThresholdSig.KeyGenTape
open SigabaNeo Turing MerkleBounds GGMHM
open GenericThresholdDec.KeyLoop (readKey emit)

theorem secrets_plain (i : ℕ) (ks : List Key) : PackTape.secrets false i ks = ks.map Prod.snd := by
  induction ks generalizing i with
  | nil => rfl
  | cons k ks ih => simp [PackTape.secrets,PackTape.secret,ih]

theorem secrets_indexed (i : ℕ) (ks : List Key) : PackTape.secrets true i ks =
    List.ofFn (fun j : Fin ks.length => GenericThresholdDec.serverKey (i+j) ks[j].2) := by
  induction ks generalizing i with
  | nil => simp [PackTape.secrets]
  | cons k ks ih =>
    rw [List.ofFn_succ]
    simp [PackTape.secrets,PackTape.secret,ih,Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem sig_gen (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig) :
    (machine false (S.machine Signature.Alg.keyGen) (encodeTuple [Signature.paramsWord b]) p.n).run
      (encodeTuple [ThresholdSig.paramsWord p]) =
      (iid (Signature.keyGen b S) p.n).map (emit GenericThresholdSig.pack) := by
  rw [run_machine]
  have e : Signature.keyGen b S = ((S.machine Signature.Alg.keyGen).run (encodeTuple [Signature.paramsWord b])).map readKey := by
    simp only [Signature.keyGen,out2,Impl.run,PMF.map_comp]; rfl
  rw [e]; congr 1; funext ks; simp [encoded,emit,GenericThresholdSig.pack,secrets_plain]

theorem dec_gen (p : ThresholdDec.Params) (b : PKE.Params) (E : Impl PKE.sig) :
    (machine true (E.machine PKE.Alg.keyGen) (encodeTuple [PKE.paramsWord b]) p.n).run
      (encodeTuple [ThresholdDec.paramsWord p]) =
      (iid (PKE.keyGen b E) p.n).map (emit GenericThresholdDec.pack) := by
  rw [run_machine]
  have e : PKE.keyGen b E = ((E.machine PKE.Alg.keyGen).run (encodeTuple [PKE.paramsWord b])).map readKey := by
    simp only [PKE.keyGen,out2,Impl.run,PMF.map_comp]; rfl
  rw [e]; congr 1; funext ks; simp [encoded,emit,GenericThresholdDec.pack,secrets_indexed]

variable {ι : Type} {z : ι → ℕ}
private abbrev ck := KM + 6*3^42*65*241

theorem seqCost {M Q : ι → Machine} (h : Poly z (fun i => (M i).cost)) (q : Poly z (fun i => (Q i).cost)) :
    Poly z (fun i => ((M i).andThenLin (Q i)).cost) :=
  (((const 500000).mul h).mul q).of_le (fun _ => Machine.cost_andThenLin_le_mul _ _)

theorem batchCost {M Q : ι → Machine} {x : ι → Word} {n : ι → ℕ}
    (m : Poly z (fun i => (M i).cost)) (q : Poly z (fun i => (Q i).cost))
    (l : Poly z (fun i => (MultiTapeTM.frame (x i)).length)) (hn : Poly z n) :
    Poly z (fun i => (KeyLoop.batch (M i) (Q i) (x i) (n i)).cost) := by
  have ht := m.of_le (fun i => MLoop.time_le_cost (M i))
  have cap := hn.mul (((const 2).mul ht).add (const 1))
  have r := (const ck).mul ((((l.add ((const 3).mul cap)).add (const 6))).pow 2)
  have a := ((const 500000).mul ((const ck).mul ((l.add (const 3)).pow 2)))
  have b := ((const KL).mul (((((l.add hn).add r).add q).add (const 1)).pow 8)).mul (m.pow 6)
  exact (a.mul b).of_le (fun i => KeyLoop.batch_cost ..)

theorem machine_cost_uniform : ∃ K d : ℕ, ∀ (idx : Bool) (M : Machine) (x : Word) (n : ℕ),
    (machine idx M x n).cost ≤ K * (n+x.length+M.cost+1)^d := by
  let I := Bool × Machine × Word × ℕ
  let z := fun i : I => i.2.2.2+i.2.2.1.length+i.2.1.cost
  have m : Poly z (fun i : I => i.2.1.cost) := linear (by intro; dsimp [z]; omega)
  have n : Poly z (fun i : I => i.2.2.2) := linear (by intro; dsimp [z]; omega)
  have x : Poly z (fun i : I => i.2.2.1.length) := linear (by intro; dsimp [z]; omega)
  have t := m.of_le (fun i => MLoop.time_le_cost i.2.1)
  have l : Poly z (fun i : I => (MultiTapeTM.frame i.2.2.1).length) :=
    (((const 2).mul x).add (const 1)).of_le (by intro; simp)
  have norm := ((const ck).mul (((const 100).mul (t.add (const 1))).pow 2)).of_le
    (fun i => NormalizeKey.cost_machine i.2.1.time)
  have mc := seqCost m norm
  have k := ((const 400).mul (n.add (const 1))).mul ((n.add t).add (const 1))
  have q := ((const ck).mul ((((const 2).mul l).add k).pow 2)).of_le
    (fun i => PackTape.pack_cost i.1 _ _ _ (Nat.le_add_right i.2.2.2 i.2.1.time))
  obtain ⟨K,d,h⟩ := batchCost (M:=fun i : I => canonical i.2.1) mc q l n
  exact ⟨K,d,fun idx M x n => h (idx,M,x,n)⟩

end Foundations.GenericThresholdSig.KeyGenTape
