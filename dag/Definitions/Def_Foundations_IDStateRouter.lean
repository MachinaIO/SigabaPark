import Definitions.Def_Foundations_IDCheckedRegisters
/-! # Reading the optional external request directly from the saved client state
Both modes receive an ordinary two-field query/state frame. The state header
holds the public key and the serialized session registers. -/
namespace Foundations.IDStateRouter
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit MerkleBounds
open IDRequestRoute (Arg)
structure Setting where
  i : Arg
  tag : W
def size (c : Setting) := IDRequestRoute.size c.i+c.tag.length
abbrev input : Input Setting size where
  D := fun c => {w : W // w.length ≤ c.i.N}
  word := fun _ x => x.val
  cap := fun c => c.i.N
  fits := fun _ x => x.property
  poly := linear (by intro c;unfold size IDRequestRoute.size;omega)
noncomputable def pack : Wire input :=
  let raw := root input
  let s := (raw.atField 1).atField 1
  tupleW [raw.atField 0,s.atField 0,IDCheckedRegisters.param input Setting.tag (linear (by intro c;unfold size;omega)),s.atField 1]
theorem packing {h : ℕ} (i : Arg) (tag q vk : W) (s : IDSessionResume.State i.r h)
    (cap : (IDCheckedRegisters.source q vk s).length ≤ i.N) :
    pack.value ⟨i,tag⟩ ⟨_,cap⟩=IDRequestRoute.packet q s.1.1.1 tag s.1.1.2 := by
  let x : input.D ⟨i,tag⟩ := ⟨_,cap⟩
  have rt : (root input).value ⟨i,tag⟩ x=IDCheckedRegisters.source q vk s := rfl
  change pack.value ⟨i,tag⟩ x=_
  simp only [pack,tuple_value,List.map_cons,List.map_nil,value_at,rt]
  simp [IDCheckedRegisters.source,IDCheckedRegisters.store,IDResumeRegisters.word,IDResumeRegisters.bank,
    nth_tuple,List.getD,IDRequestRoute.packet,IDCheckedRegisters.param]
noncomputable def decision (i : Arg) (ch : Fin 4) (marker : Option (Fin i.r)) : Machine :=
  let tag := marker.elim [] (fun j => unary j)
  let p := pack.gate ⟨i,tag⟩
  let cfg : Arg := ⟨p.bound,i.r⟩
  let d := match marker with
           | none => IDChallengePort.gate cfg ch
           | some _ => ((IDRequestRoute.route true ch).gate cfg).M
  p.M.andThenLin d
noncomputable def req {r h : ℕ} (ch : Fin 4) (marker : Option (Fin r)) (q : W) (s : IDSessionResume.State r h) :=
  match marker with
  | none => IDChallengePort.request ch q s.1.1.1 s.1.1.2
  | some j => IDRequestRoute.target true ch q s.1.1.1 (unary j) s.1.1.2
theorem execution {h : ℕ} (i : Arg) (ch : Fin 4) (mark : Option (Fin i.r)) (q vk : W)
    (s : IDSessionResume.State i.r h) (cap : (IDCheckedRegisters.source q vk s).length ≤ i.N) :
    (decision i ch mark).run (IDCheckedRegisters.source q vk s)=PMF.pure (IDRequestRoute.optionWord (req ch mark q s)) := by
  let tag := mark.elim [] (fun j => unary j)
  let p := pack.gate ⟨i,tag⟩
  let x : input.D ⟨i,tag⟩ := ⟨_,cap⟩
  have enc := packing i tag q vk s cap
  have run := pack.run ⟨i,tag⟩ x
  have len := pack.fits ⟨i,tag⟩ x
  rw [enc] at run len
  unfold decision
  rw [Machine.run_andThenLin]
  change (p.M.run (IDCheckedRegisters.source q vk s)).bind _=_
  rw [show p.M.run (IDCheckedRegisters.source q vk s)=_ from run,PMF.pure_bind]
  cases mark with
  | none => exact IDChallengePort.decision ⟨p.bound,i.r⟩ ch q s.1.1.1 s.1.1.2 len
  | some j => exact IDRequestRoute.execution ⟨p.bound,i.r⟩ true ch q s.1.1.1 (unary j) s.1.1.2 ⟨j,rfl⟩ len
end Foundations.IDStateRouter
