import Definitions.Def_Foundations_ThresholdBLSWireRows
import Definitions.Def_Foundations_ThresholdGSFlatVector

/-! One physical worker is reused for all BLS rows. Both coefficient vectors are runtime inputs. -/
namespace Foundations.ThresholdBLSRowBatch
open SigabaNeo Cslib SigabaNeo.Lattices.Algo Pairing GenericThresholdSig
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSTwistPorts
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) (N : ℕ)
def layout (w : ℕ) := [k P*N,w,k P*N,w]
def slice (col reg : ℕ) := Expr.take (k P) (.drop (col*k P) (.reg reg))
def job (i : Fin N) := tuple [slice P i 0,.reg 1,slice P i 2,.reg 3]
def queue := tuple ((List.finRange N).map (job P N))
def room (w : ℕ) := N*(2*bytes (slots (k P) w)+1)
noncomputable def batch (w : ℕ) (worker : Machine) :=
  (route (layout P N w) (queue P N)).M.andThenLin
    (MapTape.applyAll worker (GGMHM.idM (N*(2*w+1))) (room P N w) N)

theorem run (w : ℕ) (worker : Machine) (a b : Fin N → F P) (x y : W) (out : Fin N → W)
    (hx : x.length=w) (hy : y.length=w) (hout : ∀ i,(out i).length=w)
    (rows : ∀ i,worker.run (encodeTuple [bits P (a i),x,bits P (b i),y])=PMF.pure (out i)) :
    (batch P N w worker).run (encodeTuple [pack (k P) a,x,pack (k P) b,y])=PMF.pure (encodeTuple (List.ofFn out)) := by
  let ws := [pack (k P) a,x,pack (k P) b,y]
  let args := fun i => encodeTuple [bits P (a i),x,bits P (b i),y]
  let jobs := (List.finRange N).map args
  have l : ws.map List.length=layout P N w := by simp [ws,layout,hx,hy]
  have route' := route_run _ (queue P N) _ l
  have emit : eval id (encodeTuple ws) ws (queue P N)=encodeTuple jobs := by
    simp [queue,jobs,job,slice,ws,args,eval,List.map_map,Function.comp_def,ThresholdGSFlatVector.slice,bits]
  rw [emit] at route'
  have hN : jobs.length=N := by simp [jobs]
  have lim : (encodeTuple jobs).length≤room P N w := by
    apply GenericThresholdDec.tuple_bound _ _ _ hN.le
    intro z hz
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    rw [show args i=encodeTuple [bits P (a i),x,bits P (b i),y] from rfl,enc_len]
    simp [bits,hx,hy,slots]
  have all : jobs.map worker.run=(List.ofFn out).map PMF.pure := by
    simp [jobs,args,List.map_map,Function.comp_def,rows,List.ofFn_eq_map]
  have result := MapTape.applyAll_run worker (GGMHM.idM (N*(2*w+1))) jobs _ lim
  rw [hN,all,GenericThresholdDec.seq_pure,PMF.pure_bind] at result
  rw [batch,Machine.run_andThenLin,route',PMF.pure_bind,result]
  apply GGMHM.run_idM
  apply GenericThresholdDec.tuple_bound _ _ _ (by simp)
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact (hout i).le

end Foundations.ThresholdBLSRowBatch
