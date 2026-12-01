import Definitions.Def_Foundations_IDHostPost
/-! # Native replay scheduler and extraction in one machine
The ordinary input supplies private coins, both independent challenge tapes,
the public parameter word and the statement. -/
namespace Foundations.IDHostExtract
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit ShamirRoot MerkleBounds
structure Config where
  pass : IDCompiledCost.Arg
  cap : ℕ
  E : Machine
def size (k : Config) := IDCompiledCost.size k.pass+k.cap+k.E.cost
noncomputable def stage (k : Config) := IDHostSchedule.scheduler.gate k.pass
noncomputable def post (k : Config) : IDHostPost.Arg := ⟨2*(stage k).bound+2*k.cap+2,k.pass.r,k.E⟩
noncomputable def machine (k : Config) := (first k.cap (stage k)).M.andThenLin (IDHostPost.machine (post k))
def packet (k : Config) (s : IDHostSchedule.Sample k.pass) (p y : W) :=
  encodeTuple [IDHostSchedule.input.word k.pass s,encodeTuple [p,y]]
def saved (k : Config) (s : IDHostSchedule.Sample k.pass) (p y : W) :=
  encodeTuple [encodeTuple [IDHostSchedule.result s (IDHostSchedule.mix s),
    encodeTuple [IDHostSchedule.result s s.left,IDHostSchedule.input.word k.pass s]],encodeTuple [p,y]]
theorem execution (k : Config) (s : IDHostSchedule.Sample k.pass) (p y : W) (fits : (packet k s p y).length ≤ k.cap) :
    (machine k).run (packet k s p y)=k.E.run (IDHostPost.args k.pass.r (saved k s p y)) := by
  have e := IDHostSchedule.execution k.pass s
  have h : (encodeTuple [IDHostSchedule.result s (IDHostSchedule.mix s),encodeTuple [IDHostSchedule.result s s.left,IDHostSchedule.input.word k.pass s]]).length ≤ (stage k).bound := IDHostSchedule.scheduler.fits k.pass s
  have aux := (Cascade.PacketRoute.field_len _ _ (List.mem_cons_of_mem _ (List.mem_singleton_self (encodeTuple [p,y])))).trans fits
  rw [machine,Machine.run_andThenLin,packet,Cascade.PacketRoute.first_run _ _ _ [encodeTuple [p,y]] fits]
  change (((IDHostSchedule.scheduler.gate k.pass).M.run _).map _).bind _=_
  rw [e,PMF.pure_map,PMF.pure_bind]
  apply IDHostPost.execution
  change (encodeTuple [_,_]).length ≤ 2*(stage k).bound+2*k.cap+2
  have two (a b : W) : (encodeTuple [a,b]).length=2*a.length+2*b.length+2 := by simp [GGM.length_encodeTuple'];omega
  rw [two]
  omega
theorem uniform : ∃ K d : ℕ,∀ k : Config,(machine k).cost≤K*(size k+1)^d := by
  have hp : Poly size (fun k => (stage k).bound) := by
    obtain ⟨K,d,b⟩ := IDHostSchedule.scheduler.cost
    exact ⟨K,d,fun k => (b k.pass).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold size;omega) _))⟩
  have hc : Poly size Config.cap := linear (by intro k;unfold size;omega)
  have hr : Poly size (fun k => k.pass.r) := linear (by intro k;unfold size IDCompiledCost.size;omega)
  have he : Poly size (fun k => k.E.cost) := linear (by intro k;unfold size;omega)
  have hs : Poly size (fun k => IDHostPost.size (post k)) :=
    (((((const 2).mul hp).add ((const 2).mul hc)).add (const 2)).add hr).add he
  obtain ⟨K,d,b⟩ := IDHostPost.uniform
  have hpost := ((const K).mul ((hs.add (const 1)).pow d)).of_le (fun k => b (post k))
  have hf : Poly size (fun k => (first k.cap (stage k)).bound) := by
    simp only [first,Carry.onFirstFactor]
    repeat' first | with_reducible assumption | with_reducible exact const _ | with_reducible apply Poly.add | with_reducible apply Poly.mul | with_reducible apply Poly.pow
  exact (((const 500000).mul hf).mul hpost).of_le (fun k => (Machine.cost_andThenLin_le_mul ..).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (first k.cap (stage k)).cost)))
end Foundations.IDHostExtract
