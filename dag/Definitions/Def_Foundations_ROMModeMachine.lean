import Definitions.Def_Foundations_ROMDomain
import Definitions.Def_Foundations_ROMHashImpl

/-! # Domain-separated mode evaluator with uniform cost
The caller supplies a one-bit mode identifier and an n-bit message. The same tape machine
serves both modes. Each accepted request pays the full machine cost, including writing its
tagged hash query and returning its framed answer. -/
namespace Foundations.ROMModeMachine
open SigabaNeo Cslib ROM ROMHashImpl

def params (n m : ℕ) : PRF.Params := ⟨0,1,n,m⟩
def bounds (n m : ℕ) : ROM.Params := ⟨n+1,m⟩
noncomputable def handler (n m : ℕ) (q : Fin 2 × Word) : Game Word :=
  if q.2.length = n then
    (secretPrefix (params n m)).out1 (bounds n m) PRF.Alg.eval (PRF.paramsWord (params n m))
      [[decide (q.1=1)],q.2]
  else pure []

noncomputable def experiment (n m : ℕ) (A : Machine 2) (input : Word) :=
  (A.runWith (handler n m) input empty).map Prod.fst

theorem step (n m : ℕ) (q : Fin 2 × Word) (s : ROM.State) (good : Sized (bounds n m) s) :
    handler n m q s = (if q.2.length=n then ROM.hash (bounds n m) false (decide (q.1=1)::q.2)
      else pure []) s := by
  unfold handler
  split
  · rename_i hx
    have law := prefix_law (params n m) [decide (q.1=1)] q.2 rfl hx.le s
    simpa [params,bounds,Nat.add_comm] using law (by simpa [params,bounds,Nat.add_comm] using good)
  · rfl

theorem exact_modes (n m : ℕ) (A : Machine 2) (input : Word) :
    experiment n m A input = ROMDomain.ideal n m A input := by
  apply Eq.trans _ (ROMDomain.exact_modes n m A input)
  let oracle := fun q : Fin 2 × Word => if q.2.length=n then
    ROM.hash (bounds n m) false (decide (q.1=1)::q.2) else pure []
  have preserve (q : Fin 2 × Word) (s : ROM.State) (good : Sized (bounds n m) s)
      (w : Word) (t : ROM.State) (hr : (w,t) ∈ (handler n m q s).support) :
      Sized (bounds n m) t := by
    rw [step _ _ _ _ good] at hr
    split at hr
    · rename_i eq
      exact (reply_size _ _ _ _ (by simp [bounds,eq]) good (w,t) hr).2
    · change (w,t) ∈ (PMF.pure ([],s)).support at hr
      rw [PMF.mem_support_pure_iff] at hr
      cases hr; exact good
  have run := ProbOracleComp.runWith_map_state_of_invariant (handler n m) oracle id
    (Sized (bounds n m)) preserve (fun q s hs => by
      rw [show (fun (x : Word × ROM.State) => (x.1,id x.2)) = id from rfl,PMF.map_id]
      exact step _ _ _ _ hs) (A.machine.runOracle A.time input) empty (sized_empty _)
  rw [show (fun (x : Word × ROM.State) => (x.1,id x.2)) = id from rfl,PMF.map_id] at run
  exact congrArg (PMF.map Prod.fst) run

end Foundations.ROMModeMachine
