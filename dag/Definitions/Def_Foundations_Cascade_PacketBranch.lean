import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_Cascade_ContextTape

/-! # Selection between two randomized packet machines

The input supplies both arguments and a flag. Both closed programs can run
with their own clocks. Marginalization discards the unused answer, even when
the unused input is malformed.
-/
namespace Foundations.Cascade.PacketBranch
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot PacketRoute Yao.PrepWriter

def swap (N : ℕ) := tuple [field N 2,field N 1,field N 3]
def pick (N : ℕ) := blank 3 (field N 2) (field N 1)

theorem swap_run (N : ℕ) (x y flag : Word) (hi : (encodeTuple [x,y,flag]).length≤N) :
    (route N [1,2,3] (swap N)).M.run (encodeTuple [x,y,flag]) = PMF.pure (encodeTuple [y,x,flag]) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[x,y,flag]) := (field_len _ _ hv).trans hi
  simp (config:={decide:=true}) [swap,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (h x (by simp)),List.take_of_length_le (h y (by simp)),
    List.take_of_length_le (h flag (by simp))]

theorem pick_run (N : ℕ) (y x flag : Word) (hi : (encodeTuple [y,x,flag]).length≤N) :
    (route N [1,2,3] (pick N)).M.run (encodeTuple [y,x,flag]) = PMF.pure (if flag=[] then x else y) := by
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hi]
  have h (v : Word) (hv : v∈[y,x,flag]) := (field_len _ _ hv).trans hi
  by_cases hf : flag=[] <;>
    simp (config:={decide:=true}) [pick,blank,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,hf,
      List.take_of_length_le (h x (by simp)),List.take_of_length_le (h y (by simp))]

noncomputable def stage (N : ℕ) (a b : Stage) :=
  let B := 4*(N+a.bound+b.bound+2)
  seq (first B a) (seq (route B [1,2,3] (swap B)) (seq (first B b) (route B [1,2,3] (pick B))))

theorem run_stage (N : ℕ) (a b : Stage) (x y flag : Word) (hi : (encodeTuple [x,y,flag]).length≤N) :
    (stage N a b).M.run (encodeTuple [x,y,flag]) = if flag=[] then a.M.run x else b.M.run y := by
  let B := 4*(N+a.bound+b.bound+2)
  have hlen := hi
  rw [PRFMAC.length_three] at hlen
  rw [stage,ShamirRoot.seq,Machine.run_andThenLin,first_run _ _ _ _ (hi.trans (by omega)),PMF.bind_map]
  trans (a.M.run x).bind fun u => (b.M.run y).map fun v => if flag=[] then u else v
  · apply Probability.PMF.bind_congr_on_support
    intro u hu
    have hlu := (ElGamalM.length_le_time_of_mem _ _ _ hu).trans (a.M.time_le_cost.trans a.cost)
    rw [Function.comp_apply,followed _ _ _ _ (swap_run _ _ _ _ (by rw [PRFMAC.length_three];omega)),
      ShamirRoot.seq,Machine.run_andThenLin,first_run _ _ _ _ (by rw [PRFMAC.length_three];omega),
      PMF.bind_map,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro v hv
    have hlv := (ElGamalM.length_le_time_of_mem _ _ _ hv).trans (b.M.time_le_cost.trans b.cost)
    exact pick_run _ _ _ _ (by rw [PRFMAC.length_three];omega)
  · by_cases h : flag=[]
    · simp only [h,ite_true,show ∀ u : Word,(b.M.run y).map (fun _ => u)=PMF.pure u from fun _ => PMF.map_const ..,PMF.bind_pure]
    · simp [h];exact PMF.map_id _

end Foundations.Cascade.PacketBranch
