import Definitions.Def_Foundations_IDHostFields
/-! # Closed two-pass scheduler on a saved source and two physical challenge banks -/
set_option maxHeartbeats 1800000
namespace Foundations.IDHostSchedule
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit IDCompiledCost
open IDChallengeBankTape (answers history)
open IDNamedFork (C evaluate)
open MerkleBounds SigabaNeo.Tape GlueP GGMHM
structure Sample (i : Arg) where
  x : W
  bits : W
  left : Fin i.r → C i.h
  right : Fin i.r → C i.h
  fits : (IDPairLoader.outer bits x).length ≤ i.N
def src {i : Arg} (s : Sample i) := IDPairLoader.outer s.bits s.x
def input : Input Arg size where
  D := Sample
  word := fun _ s => encodeTuple [src s,answers (List.ofFn s.left),answers (List.ofFn s.right)]
  cap := fun i => 2*i.N+4*(i.r*(2*i.h+1))+3
  fits := by intro i s;have H := s.fits;simp [GGM.length_encodeTuple',IDForkBankWires.width,src] at *;omega
  poly := by have hn := pn;have hr := pr;have hh := ph
             repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul
variable {a : Input Arg size}
noncomputable def frozen (u : Wire a) : Input Arg size :=
  ⟨a.D,u.value,fun i => (u.gate i).bound,u.fits,u.cost⟩
noncomputable def follow (u : Wire a) (v : Wire (frozen u)) : Wire a := u.feed v.gate v.value v.run v.cost
def result {i : Arg} (s : Sample i) (v : Fin i.r → C i.h) :=
  let p := evaluate i.A s.x s.bits v
  encodeTuple [p.1,IDBankRouting.enc (src s,(List.ofFn v).drop p.2.length,p.2.take i.r)]
noncomputable def pass (s : (i : Arg) → a.D i → Sample i) (v : (i : Arg) → a.D i → Fin i.r → C i.h)
    (u : Wire a) (hu : ∀ i d,u.value i d=IDBankRouting.enc (src (s i d),List.ofFn (v i d),[])) : Wire a :=
  let out := fun i d => (evaluate i.A (s i d).x (s i d).bits (v i d)).1
  let state := fun i d =>
    let l := (evaluate i.A (s i d).x (s i d).bits (v i d)).2
    IDBankRouting.enc (src (s i d),(List.ofFn (v i d)).drop l.length,l.take i.r)
  let raw := u.feed (fun i => ⟨IDCompiledPass.machine i.A i.N i.r i.h,_,le_rfl⟩)
    (fun i d => Inline.pairOut (out i d) (state i d)) (by
      intro i d;rw [hu];exact IDCompiledPass.execution _ _ _ _ _ (s i d).fits) IDCompiledCost.compiled
  unpack raw out state (by intros;rfl)
noncomputable def first : Wire input :=
  let t := root input
  let args := tupleW [t.atField 0,t.atField 1,literal input []]
  let p := pass (a:=input) (fun _ s => s) (fun _ s => s.left) args (by
    intro i d;dsimp only [args,t] at *;rw [tuple_value];simp only [List.map_cons,List.map_nil,value_at];change encodeTuple [nth 0 (input.word i d),nth 1 (input.word i d),[]]=_;simp [input,nth_tuple,List.getD,IDBankRouting.enc,history];try rfl)
  p.pair t
theorem first_value (i : Arg) (s : Sample i) : first.value i s=encodeTuple [result s s.left,input.word i s] := rfl
def mask {i : Arg} (s : Sample i) := nth 0 (evaluate i.A s.x s.bits s.left).1
def mix {i : Arg} (s : Sample i) (j : Fin i.r) := if Tape.hd ((mask s).drop j.val) then s.left j else s.right j
noncomputable abbrev F : Input Arg size := frozen first
noncomputable def orig := (root F).atField 1
noncomputable def prior := (root F).atField 0
theorem orig_val (i : Arg) (s : Sample i) : orig.value i s=input.word i s := by
  simp only [orig,value_at];change nth 1 (encodeTuple [_,input.word i s])=_;simp [nth_tuple,List.getD]
theorem prior_val (i : Arg) (s : Sample i) : prior.value i s=result s s.left := by
  simp only [prior,value_at];change nth 0 (encodeTuple [result s s.left,_])=_;simp [nth_tuple,List.getD]
noncomputable def mux : Wire F :=
  let t := tupleW [((prior.atField 0).atField 0),orig.atField 1,orig.atField 2]
  t.feed (fun i => Cascade.PacketRoute.route (t.gate i).bound [1,2,3] (IDForkBankWires.mixed i.h i.r))
    (fun _ s => answers (List.ofFn (mix s))) (by
      intro i s
      have eq : t.value i s=encodeTuple [mask s,answers (List.ofFn s.left),answers (List.ofFn s.right)] := by
        rw [tuple_value];simp only [List.map_cons,List.map_nil,value_at];rw [prior_val i s,orig_val i s];simp [result,input,nth_tuple,List.getD,mask]
      have H := t.fits i s;rw [eq] at H ⊢
      rw [Cascade.PacketRoute.route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl H]
      exact congrArg PMF.pure (IDForkBankWires.value s.left s.right (mask s))) (by
        have ht := t.cost
        have hc : P (fun i => (IDForkBankWires.mixed i.h i.r).bound) := by
          apply ((const 1).add (pr.mul (((const 20).mul (pr.add (const 1)) |>.mul (ph.add (const 1))).add ((const 40).mul (ph.add (const 1)))))).of_le
          intro i;simpa [IDForkBankWires.mixed] using IDForkBankWires.count i.h i.r (List.range i.r) (by intro j hj;exact (List.mem_range.mp hj).le)
        simp only [Cascade.PacketRoute.route,List.length_cons,List.length_nil]
        repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow)
noncomputable def second : Wire F :=
  let args := tupleW [orig.atField 0,mux,literal F []]
  let p := pass (a:=F) (fun _ s => s) (fun _ s => mix s) args (by
    intro i d;rw [tuple_value];simp only [List.map_cons,List.map_nil,value_at];rw [orig_val i d];change encodeTuple [nth 0 (input.word i d),answers (List.ofFn (mix d)),[]]=_;simp [input,nth_tuple,List.getD,IDBankRouting.enc,history];try rfl)
  p.pair (root F)
noncomputable def scheduler := follow first second
theorem execution (i : Arg) (s : Sample i) :
    (scheduler.gate i).M.run (input.word i s)=PMF.pure (encodeTuple [result s (mix s),encodeTuple [result s s.left,input.word i s]]) :=
  scheduler.run i s
theorem uniform : ∃ K d : ℕ,∀ i : Arg,(scheduler.gate i).M.cost≤K*(size i+1)^d := by
  obtain ⟨K,d,H⟩ := scheduler.cost;exact ⟨K,d,fun i => (scheduler.gate i).cost.trans (H i)⟩
end Foundations.IDHostSchedule
