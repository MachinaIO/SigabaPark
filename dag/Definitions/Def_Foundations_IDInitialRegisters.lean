import Definitions.Def_Foundations_IDPublicBankBoot
/-! # Sampling initial registers directly from a runtime identification input
The zero-draw case initializes a marked verifier. In the normalized verifier
the public sampler runs once for each permitted adversary tick. -/
namespace Foundations.IDInitialRegisters
open SigabaNeo Cslib IDHostCircuit MerkleBounds
noncomputable def pack : Wire IDNativeOutput.raw := (root IDNativeOutput.raw).pair (literal IDNativeOutput.raw [])
noncomputable def machine (M : Machine) (N Q r : ℕ) :=
  (pack.gate N).M.andThenLin (IDPublicBankBoot.machine M (N+M.time) Q r)
theorem law (M : Machine) (p : ID.Params) (N Q r h : ℕ) (vk : W) (bound : (IDRelayGame.input p vk).length≤N) :
    (machine M N Q r).run (IDRelayGame.input p vk)=
      (Probability.PMF.iid (M.run (IDRelayGame.input p vk)) Q).map
        (fun v => IDCheckedRegisters.store vk (IDSessionResume.initial r h (List.ofFn v))) := by
  rw [machine,Machine.run_andThenLin,show (pack.gate N).M.run (IDRelayGame.input p vk)=PMF.pure (encodeTuple [IDRelayGame.input p vk,[]]) from pack.run _ ⟨_,bound⟩,PMF.pure_bind]
  exact IDPublicBankBoot.draw M p _ Q r h vk [] (Nat.le_add_left ..) (bound.trans (Nat.le_add_right ..)) (Nat.zero_le _)
theorem empty (M : Machine) (p : ID.Params) (N r h : ℕ) (vk : W) (bound : (IDRelayGame.input p vk).length≤N) :
    (machine M N 0 r).run (IDRelayGame.input p vk)=PMF.pure (IDCheckedRegisters.store vk (IDSessionResume.initial r h [])) := by
  rw [law M p N 0 r h vk bound];simp [Probability.PMF.iid]
structure Job where
  M : Machine
  N : ℕ
  Q : ℕ
  r : ℕ
def size (i : Job) := i.M.cost+i.N+i.Q+i.r
theorem uniform : ∃ K d : ℕ,∀ i : Job,(machine i.M i.N i.Q i.r).cost≤K*(size i+1)^d := by
  have m : Poly size (fun i => i.M.cost) := linear (by intro i;unfold size;omega)
  have n : Poly size Job.N := linear (by intro i;unfold size;omega)
  have q : Poly size Job.Q := linear (by intro i;unfold size;omega)
  have r : Poly size Job.r := linear (by intro i;unfold size;omega)
  have time := m.of_le (f:=fun i => i.M.time) (fun i => Nat.le_add_right ..)
  have f := n.add time
  have cap := ((q.add (const 2)).mul (((const 2).mul f).add (const 1))).add r
  obtain ⟨K,d,H⟩ := IDPublicBankBoot.build.cost
  let j := fun i : Job => (⟨(i.Q+2)*(2*(i.N+i.M.time)+1),i.r⟩ : IDPublicBankBoot.Arg)
  have post := ((const K).mul ((cap.add (const 1)).pow d)).of_le
    (fun i => (IDPublicBankBoot.build.gate (j i)).cost.trans (H _))
  obtain ⟨L,e,G⟩ := FSSigningBank.uniform
  have loop := ((const L).mul ((((((f.add q).add m).add m).add post).add (const 1)).pow e)).of_le
    (fun i => G i.M (IDPublicBankBoot.build.gate (j i)).M (i.N+i.M.time) i.Q)
  obtain ⟨P,b,F⟩ := pack.cost
  have header := ((const P).mul ((n.add (const 1)).pow b)).of_le (fun i => (pack.gate i.N).cost.trans (F _))
  exact (((const 500000).mul header).mul loop).of_le (fun i => Machine.cost_andThenLin_le_mul ..)
end Foundations.IDInitialRegisters
