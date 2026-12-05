import Definitions.Def_Foundations_IDResumeRegisters
/-! # Compiled post-call transition for arbitrary source requests
The input contains the request, saved registers, the delivered challenge and
the validated verdict bit. The output contains the answer and the complete
register word to install before resuming the adversary. -/
namespace Foundations.IDResumeCircuit
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit IDNormalSlot MerkleBounds
open IDRequestRoute (Arg input)
noncomputable def applyRaw {I : Type} {z : I → ℕ} {a : Input I z}
    (u : Wire a) (f : Wire IDNativeOutput.raw) : Wire a :=
  u.feed (fun i => f.gate (u.gate i).bound)
    (fun i x => f.value (u.gate i).bound ⟨u.value i x,u.fits i x⟩)
    (fun i x => f.run _ ⟨_,u.fits i x⟩) (by
      obtain ⟨K,d,hh⟩ := f.cost
      exact ((const K).mul ((u.cost.add (const 1)).pow d)).of_le (fun i => hh (u.gate i).bound))
theorem eqPure {a b : W} (h : PMF.pure a=PMF.pure b) : a=b := by
  have v : a∈(PMF.pure b).support := by rw [←h];simp
  simpa using v
noncomputable def post (ch : Fin 4) : Wire input :=
  let rootW := root input
  let q := rootW.atField 0
  let s := rootW.atField 1
  let c := rootW.atField 2
  let flag := rootW.atField 3
  let phase := s.atField 0
  let bank := s.atField 1
  let stream := s.atField 2
  let log := s.atField 3
  let nil := literal input []
  let yes := literal input [true]
  let choose := IDMarkedDispatch.choose
  let reply := fun a b rows hist => a.pair (tupleW [b,rows,stream.part false,hist])
  let quiet := reply nil phase bank log
  if ch=0 then reply (choose phase yes nil (stream.atField 0)) phase bank log
  else if ch=1 then reply nil yes bank log
  else
    let idx := q.atField 0
    let msg := q.atField 1
    let old := lookup Arg.r IDRequestRoute.pr idx bank
    let dec := IDSlotDecode.decode Arg.r IDRequestRoute.pr q
    let localOut := applyRaw (tupleW [old,msg,c,flag]) (IDSlotTransition.gate (ch=2))
    let rows := IDBankPatch.patch Arg.r IDRequestRoute.pr idx bank (localOut.atField 1)
    let newLog := if ch=2 then choose old nil (log.cat (tupleW [tupleW [msg,c]])) log else log
    let changed := reply (localOut.atField 0) phase rows newLog
    choose phase yes (choose dec nil quiet changed) quiet
attribute [local irreducible] post
theorem uniform : ∃ K d : ℕ,∀ (i : Arg) (ch : Fin 4),((post ch).gate i).M.cost≤K*(IDRequestRoute.size i+1)^d := by
  let g := fun (c : Fin 4) (i : Arg) => ((post c).gate i).bound
  have poly (s : Finset (Fin 4)) : Poly IDRequestRoute.size (fun i => ∑ c ∈ s,g c i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (const (z:=IDRequestRoute.size) 0)
    | insert j s h ih => simpa only [Finset.sum_insert h] using ((post j).cost.add ih)
  obtain ⟨K,d,b⟩ := poly Finset.univ
  refine ⟨K,d,fun i c => ((post c).gate i).cost.trans ((?_ : g c i ≤ _).trans (b i))⟩
  exact Finset.single_le_sum (fun k _ => Nat.zero_le (g k i)) (Finset.mem_univ c)
end Foundations.IDResumeCircuit
