import Definitions.Def_Foundations_PRFOutputBlocksGenerator
import Definitions.Def_Foundations_GeneralLamportMask

/-! General Lamport secret expansion at the public index encodings. The loop
stores only its call queue and answers, and invokes one shared PRF evaluator. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open RevocationTree PRFOutputBlocks
open RevocationTree.SenderPrep (arg)
abbrev W := List Bool

def requestBound (p : PRF.Params) := 2*((PRF.paramsWord p).length+p.keyLen+p.inLen)+3

def prepareP (p : PRF.Params) (xs : List W) : Prog 42 :=
  .prim (.copy 10 0) ⨾ PRFOutputBlocks.Tape.packs (PRF.paramsWord p) (requestBound p) xs

theorem prepare_flags (p : PRF.Params) (xs : List W) :
    (prepareP p xs).LoopFree ∧ (prepareP p xs).CoinFree := by
  have h := PRFOutputBlocks.Tape.pack_flags (PRF.paramsWord p) (requestBound p) xs
  exact ⟨⟨trivial,h.1⟩,Bool.and_eq_true_iff.mpr ⟨rfl,h.2⟩⟩

noncomputable def prepare (p : PRF.Params) (xs : List W) := pM (prepareP p xs) p.keyLen

theorem args_fit (p : PRF.Params) (k x : W) (hk : k.length=p.keyLen) (hx : x.length=p.inLen) :
    (arg (PRF.paramsWord p) k x).length ≤ requestBound p := by
  simp [arg,requestBound,encodeTuple_cons,encodeTuple_nil,hk,hx];omega

theorem prepare_run (p : PRF.Params) (xs : List W) (k : W) (hk : k.length=p.keyLen)
    (hx : ∀ x∈xs,x.length=p.inLen) :
    (prepare p xs).run k=PMF.pure (encodeTuple (xs.map (arg (PRF.paramsWord p) k))) := by
  rw [prepare,run_pM _ (prepare_flags ..).1 (prepare_flags ..).2 _ _ hk.le,prepareP,run_seq,run_prim,
    PRFOutputBlocks.Tape.pack_law _ _ _ _ (by rfl) (by
      intro x h; exact args_fit p k x hk (hx x h))]
  rfl

def prepareCost (p : PRF.Params) (n : ℕ) := KM*
  (p.keyLen+n*(22*requestBound p+p.inLen+(PRF.paramsWord p).length+16)+4)^2

theorem prepare_cost (p : PRF.Params) (xs : List W) (hx : ∀ x∈xs,x.length=p.inLen) :
    (prepare p xs).cost ≤ prepareCost p xs.length := by
  apply (cost_pM_le _ (prepare_flags p xs).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have h := PRFOutputBlocks.Tape.count_pack (PRF.paramsWord p) (requestBound p) p.inLen xs
    (fun x hx' => (hx x hx').le)
  simp only [prepareP,pcount];omega

noncomputable def blockBound (p : PRF.Params) (I : Impl PRF.sig) :=
  requestBound p + (Generator.evaluator I).time

noncomputable def expand (p : PRF.Params) (I : Impl PRF.sig) (xs : List W) :=
  (prepare p xs).andThenLin (Batch.machine (Generator.evaluator I)
    (idM (xs.length*(2*p.outLen+1))) (blockBound p I) xs.length 0)

theorem expand_run (p : PRF.Params) (I : Impl PRF.sig) (F : W → W → W) (xs : List W) (k : W)
    (hk : k.length=p.keyLen) (hx : ∀ x∈xs,x.length=p.inLen)
    (hF : ∀ x∈xs,PRF.eval p I k x=PMF.pure (F k x))
    (hw : ∀ x∈xs,(F k x).length=p.outLen) :
    (expand p I xs).run k=PMF.pure (encodeTuple (xs.map (F k))) := by
  have calls (ys : List W) (h : ∀ y∈ys,PRF.eval p I k y=PMF.pure (F k y)) :
      Batch.allCalls (Generator.evaluator I) (ys.map (arg (PRF.paramsWord p) k)) =
        PMF.pure (ys.map (F k)) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp [Batch.allCalls,Generator.evaluator_run,h y (.head ..),ih (fun x hx => h x (.tail _ hx)),PMF.pure_map]
  have hB := Batch.run_machine (Generator.evaluator I) (idM (xs.length*(2*p.outLen+1)))
    (blockBound p I) (xs.map (arg (PRF.paramsWord p) k)) [] (Nat.le_add_left ..) (by
      intro v hv; obtain ⟨x,hx',rfl⟩ := List.mem_map.mp (by simpa using hv)
      exact (args_fit p k x hk (hx x hx')).trans (Nat.le_add_right ..))
  simp only [List.length_map,List.length_nil,List.append_nil,List.nil_append] at hB
  rw [expand,Machine.run_andThenLin,prepare_run _ _ _ hk hx,PMF.pure_bind,hB,calls xs hF,PMF.pure_bind,
    run_idM _ _ (by rw [Glue.length_encodeTuple_eq _ p.outLen (by simpa using hw),List.length_map])]

noncomputable def expandCost (p : PRF.Params) (I : Impl PRF.sig) (n : ℕ) :=
  let c := Batch.capacity (blockBound p I) (n+0)
  500000*prepareCost p n*(MLoop.loopC (Batch.rotate c) (idM (n*(2*p.outLen+1))) c n *
    (Generator.evaluator I).cost^6)

theorem expand_cost (p : PRF.Params) (I : Impl PRF.sig) (xs : List W) (hx : ∀ x∈xs,x.length=p.inLen) :
    (expand p I xs).cost ≤ expandCost p I xs.length :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (prepare_cost p xs hx)) (Batch.machine_cost ..))

end Foundations.GeneralLamport.Native
