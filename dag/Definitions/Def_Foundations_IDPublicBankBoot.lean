import Definitions.Def_Foundations_FSSigningBank
import Definitions.Def_Foundations_IDGeneratedSessions
/-! # Loading the public input and a fresh transcript bank onto the wrapper tapes
The sampler takes the actual public game input at runtime. A bounded repeated
loop draws one transcript per original machine tick. The final circuit installs
the verification key, empty verifier slots, ordered transcript tail and empty log. -/
namespace Foundations.IDPublicBankBoot
open SigabaNeo Cslib IDHostCircuit MerkleBounds Turing.MultiTapeTM
open SigabaNeo.Tape.Prog
structure Arg where
  room : ℕ
  r : ℕ
def size (i : Arg) := i.room+i.r
abbrev input : Input Arg size where
  D := fun i => {w : W // w.length≤ i.room}
  word := fun _ x => x.val
  cap := Arg.room
  fits := fun _ x => x.property
  poly := linear (fun i => by unfold size;omega)
def vacant (r : ℕ) := encodeTuple (List.replicate r ([] : W))
theorem length_vacant (r : ℕ) : (vacant r).length=r := by
  induction r with
  | zero => rfl
  | succ n ih => simpa [vacant,List.replicate_succ,encodeTuple_cons,frame] using congrArg Nat.succ ih
noncomputable def build : Wire input :=
  let raw := root input
  let vk := (raw.atField 0).atField 1
  let bank := IDCheckedRegisters.param input (fun i => vacant i.r) (linear (fun i => by rw [length_vacant];unfold size;omega))
  let history := (raw.part false).part false
  let regs := tupleW [literal input [false],bank,history,literal input []]
  vk.pair regs
theorem installed (i : Arg) (p : ID.Params) (vk seed : W) (ts : List W) (h : ℕ)
    (fit : (FSSigningBank.packet (IDRelayGame.input p vk) seed ts).length≤ i.room) :
    (build.gate i).M.run (FSSigningBank.packet (IDRelayGame.input p vk) seed ts)=
      PMF.pure (IDCheckedRegisters.store vk (IDSessionResume.initial i.r h ts)) := by
  let d : input.D i := ⟨_,fit⟩
  have base : (root input).value i d=FSSigningBank.packet (IDRelayGame.input p vk) seed ts := rfl
  have key : (((root input).atField 0).atField 1).value i d=vk := by
    simp [value_at,base,FSSigningBank.packet,IDRelayGame.input,nth_tuple,List.getD]
  have tail : (((root input).part false).part false).value i d=encodeTuple ts := by
    change dropFrame (dropFrame (encodeTuple ([_,seed]++ts)))=_
    simp [encodeTuple_cons]
  have b : IDResumeRegisters.bank ((IDNormalHost.empty i.r h).2)=vacant i.r := by
    simp [IDResumeRegisters.bank,IDNormalHost.empty,IDRequestRoute.slot,List.ofFn_const,vacant]
  have run := build.run i d
  apply run.trans
  apply congrArg PMF.pure
  unfold build
  change encodeTuple [_,(tupleW _).value i d]=_
  rw [tuple_value]
  simp only [List.map_cons,List.map_nil,key,tail]
  change encodeTuple [vk,encodeTuple [[false],vacant i.r,encodeTuple ts,[]]]=_
  simp [IDCheckedRegisters.store,IDSessionResume.initial,IDResumeRegisters.word,b,encodeTuple_nil,IDNormalHost.empty] at *
noncomputable def machine (M : Machine) (F Q r : ℕ) :=
  FSSigningBank.boot M (build.gate ⟨(Q+2)*(2*F+1),r⟩).M F Q
theorem draw (M : Machine) (p : ID.Params) (F Q r h : ℕ) (vk seed : W)
    (sample : M.time≤F) (key : (IDRelayGame.input p vk).length≤F) (hs : seed.length≤F) :
    (machine M F Q r).run (encodeTuple [IDRelayGame.input p vk,seed])=
    (Probability.PMF.iid (M.run (IDRelayGame.input p vk)) Q).map
      (fun v => IDCheckedRegisters.store vk (IDSessionResume.initial r h (List.ofFn v))) := by
  rw [machine,FSSigningBank.ordered _ _ _ _ _ _ sample key hs,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  apply installed
  have cap := Glue.length_encodeTuple_le ([IDRelayGame.input p vk,seed]++List.ofFn v) F (by
    intro w hw
    rcases List.mem_append.mp hw with a|a
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at a;rcases a with rfl|rfl <;> assumption
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp a
      exact (MLoop.length_le_time_of_mem_run M _ _ ((Probability.PMF.mem_support_iid_iff _ _).mp hv j)).trans sample)
  have len : ([IDRelayGame.input p vk,seed]++List.ofFn v).length=Q+2 := by simp
  rw [len] at cap
  exact cap
end Foundations.IDPublicBankBoot
