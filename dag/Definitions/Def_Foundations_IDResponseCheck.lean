import Definitions.Def_Foundations_IDVerifierDecision
/-! # Native normalized verifier on a common public input
The commitment, external challenge and response have variable contents. Both
verifier transitions and the public parameter header are charged. -/
namespace Foundations.IDResponseCheck
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit MerkleBounds
structure Arg where
  p : ID.Params
  I : Impl ID.sig
  h : ℕ
  N : ℕ
def size (i : Arg) := i.N+i.h+(ID.paramsWord i.p).length+(i.I.machine ID.Alg.verify1).cost+(i.I.machine ID.Alg.verify2).cost
structure Data (i : Arg) where
  vk : W
  t : W
  c : IDNamedFork.C i.h
  z : W
  keep : W → W
  good : W → W → W → Prop
  laws : IDDirectBridge.Laws i.p i.I i.h vk keep good
  fits : (encodeTuple [ID.paramsWord i.p,vk,t,List.ofFn c,z]).length ≤ i.N
def inp : Input Arg size where
  D := Data
  word := fun i s => encodeTuple [ID.paramsWord i.p,s.vk,s.t,List.ofFn s.c,s.z]
  cap := Arg.N
  fits := fun _ s => s.fits
  poly := linear (by intro i;unfold size;omega)
noncomputable def test : Wire inp :=
  let u := root inp
  let f := u.atField
  let q := tupleW [f 0,f 1,f 2]
  let kept := q.feed (fun i => ⟨IDVerifierDecision.keeper (i.I.machine ID.Alg.verify1),_,le_rfl⟩)
    (fun _ s => s.keep s.t) (by
      intro i s
      have e : q.value i s=encodeTuple [ID.paramsWord i.p,s.vk,s.t] := by
        rw [tuple_value];simp only [List.map_cons,List.map_nil,f,value_at];change encodeTuple [nth 0 (inp.word i s),nth 1 (inp.word i s),nth 2 (inp.word i s)]=_;simp [inp,nth_tuple,List.getD]
      rw [e];exact IDVerifierDecision.keep_run s.laws s.t) (by
      obtain ⟨K,d,H⟩ := IDVerifierDecision.keep_cost
      exact ⟨K,d,fun i => (H _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold size;omega) _))⟩)
  let args := tupleW [f 0,f 1,tupleW [kept,f 3],f 4]
  args.feed (fun i => ⟨IDVerifierDecision.flag (i.I.machine ID.Alg.verify2),_,le_rfl⟩)
    (fun _ s => @ite W (s.good s.t (List.ofFn s.c) s.z) (Classical.propDecidable _) [true] [false]) (by
      intro i s
      have e : args.value i s=encodeTuple [ID.paramsWord i.p,s.vk,SchnorrID.vstOf (s.keep s.t) (List.ofFn s.c),s.z] := by
        have h (j : ℕ) : (f j).value i s=nth j (inp.word i s) := value_at .. 
        have k : kept.value i s=s.keep s.t := rfl
        have T (ws : List (Wire inp)) := tuple_value ws i s
        simp only [args,T,List.map_cons,List.map_nil,h,k];simp [inp,nth_tuple,List.getD,SchnorrID.vstOf]
      rw [e];exact IDVerifierDecision.flag_run s.laws s.t (List.ofFn s.c) s.z (by simp)) (by
      obtain ⟨K,d,H⟩ := IDVerifierDecision.flag_cost
      exact ⟨K,d,fun i => (H _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold size;omega) _))⟩)
open Classical in
theorem execution (i : Arg) (s : Data i) :
    (test.gate i).M.run (inp.word i s)=PMF.pure (if s.good s.t (List.ofFn s.c) s.z then [true] else [false]) := test.run i s
theorem uniform : ∃ K d : ℕ,∀ i : Arg,(test.gate i).M.cost≤K*(size i+1)^d :=
  test.cost.of_le (fun i => (test.gate i).cost)
end Foundations.IDResponseCheck
