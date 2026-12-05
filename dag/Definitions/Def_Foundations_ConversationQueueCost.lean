import Definitions.Def_Foundations_ConversationQueue
import Definitions.Def_Foundations_Impl_GGM_HMain

/-! # Uniform clock and description bound for the one-view hybrid test -/
namespace Foundations.ConversationQueue
open SigabaNeo MerkleBounds RevocationTree.Batch
variable {ι : Type} {z : ι → ℕ}
local notation "P" => Poly z

theorem batch_poly (M D : ι → Machine) (F n s : ι → ℕ)
    (m : P (fun a => (M a).cost)) (d : P (fun a => (D a).cost)) (f : P F) (k : P n) (t : P s) :
    P (fun a => (RevocationTree.Batch.machine (M a) (D a) (F a) (n a) (s a)).cost) := by
  let N := fun a => capacity (F a) (n a+s a)
  have nb : P N := (k.add t).mul (((const 2).mul f).add (const 1))
  have rot := ((const GGMHM.KM).mul ((((const 16).mul nb).add (const 20)).pow 2)).of_le
    (fun a => rotate_cost (N a))
  have clock := ((const GGMHM.KL).mul (((((nb.add k).add rot).add d).add (const 1)).pow 8)).of_le
    (fun a => GGMHM.loopC_le (rotate (N a)) (D a) (N a) (n a))
  exact (clock.mul (m.pow 6)).of_le (fun a => machine_cost ..)

structure Resources where
  real : Machine
  sim : Machine
  test : Machine
  width : ℕ
  before : ℕ
  after : ℕ

private def size (a : Resources) := a.width+a.before+a.after+a.real.cost+a.sim.cost+a.test.cost

theorem uniform : ∃ K d : ℕ, ∀ (R S D : Machine) (F i j : ℕ),
    (machine R S D F i j).cost ≤ K*(F+i+j+R.cost+S.cost+D.cost+1)^d := by
  let B := Poly size
  have f : B Resources.width := linear (fun a => by unfold size;omega)
  have i : B Resources.before := linear (fun a => by unfold size;omega)
  have j : B Resources.after := linear (fun a => by unfold size;omega)
  have r : B (fun a => a.real.cost) := linear (fun a => by unfold size;omega)
  have s : B (fun a => a.sim.cost) := linear (fun a => by unfold size;omega)
  have d : B (fun a => a.test.cost) := linear (fun a => by unfold size;omega)
  have norm := batch_poly _ _ _ _ _ s d f j ((const 2).add i)
  have loops := batch_poly _ _ _ _ _ r norm f i (j.add (const 2))
  have p : B (fun a => (prepare a.width (a.before+a.after)).cost) := by
    apply Poly.of_le (hh:=fun a => prepare_cost a.width (a.before+a.after))
    have a := ((const 4).mul f).add (const 2)
    have b := (const 2).mul (((const 8).mul (f.add (const 1))).add (const 2))
    have c := (i.add j).mul (((const 5).mul f).add (const 3))
    have e := (const 2).mul (((const 5).mul f).add (const 2))
    exact (const GGMHM.KM).mul ((((a.add b).add ((c.add e).add (const 1))).add (const 2)).pow 2)
  have all := (((const 500000).mul p).mul loops).of_le
    (fun a => Machine.cost_andThenLin_le_mul (prepare a.width (a.before+a.after))
      (ConversationBatch.machine a.real a.sim a.test a.width a.before a.after 2))
  obtain ⟨K,d,h⟩ := all
  exact ⟨K,d,fun R S D F i j => h ⟨R,S,D,F,i,j⟩⟩

end Foundations.ConversationQueue
