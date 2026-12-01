import Definitions.Def_Foundations_ThresholdBLSSetupMatrix
import Definitions.Def_Foundations_ThresholdBLSVectorCost

/-! A clocked setup retains the ordinary challenge key across rejection sampling and computes all public row commitments. -/
namespace Foundations.ThresholdBLSSetupTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSVectors
open ThresholdBLSTwistPorts (pointSize point_len)
open ThresholdBLSEmbedding RSAHashWires RSAHashStages ShamirRoot
open PrimeShamirTapeSchemes (pack)
variable (P : Certified.Params) {N d : ℕ}
def compactOne (i : Fin N) := Expr.take (k P) (.drop (i.val*ThresholdBLSSetupMatrix.wordWidth P) (.reg 0))
def compact := ThresholdBLSMaskWords.concat (List.ofFn fun i : Fin N => compactOne P i)
def routeArgs (c : Fin N → F P) := tuple [.literal (pack (k P) c),.reg 1,compact P (N:=N),.literal (P.val.encTwist P.val.gen2)]
def cap := bytes [0,pointSize P]
noncomputable def pipeline (pre sampler post : Machine) (cap : ℕ) :=
  (pre.andThenLin (Carry.onFirst sampler cap)).andThenLin post

private theorem pipeline_run {X : Type} (pre sampler post : Machine) (cap : ℕ)
    (pk : W) (μ : PMF X) (offset result : X → W)
    (first : pre.run (encodeTuple [pk])=PMF.pure (MultiTapeTM.frame [] ++ encodeTuple [pk]))
    (lim : (MultiTapeTM.frame ([] : W) ++ encodeTuple [pk]).length≤cap)
    (draw : sampler.run []=μ.map offset)
    (last : ∀ x,post.run (encodeTuple [offset x,pk])=PMF.pure (result x)) :
    (pipeline pre sampler post cap).run (encodeTuple [pk])=μ.map result := by
  rw [pipeline,Machine.run_andThenLin,Machine.run_andThenLin,first,PMF.pure_bind,
    Carry.run_onFirst _ _ [] (encodeTuple [pk]) lim,draw,PMF.map_comp,PMF.bind_map,←PMF.bind_pure_comp]
  apply congrArg (PMF.bind μ)
  funext x
  exact last x

noncomputable def machine (m : ThresholdBLSSetupMatrix.Matrix P (N:=N) (d:=d)) (c : Fin N → F P) (t : ℕ) :=
  let keys := ThresholdBLSRowBatch.batch P N (pointSize P) (g2 P).M
  let widths := [ThresholdBLSSetupMatrix.wordWidth P*N,pointSize P]
  pipeline (route [pointSize P] (tuple [.literal [],.reg 0])).M (ThresholdBLSSetupMatrix.machine P m t)
    (save widths (routeArgs P c) ⟨keys,keys.cost,le_rfl⟩).M (cap P)

theorem compact_run (v : Fin N → F P) (pk : W) :
    eval id (encodeTuple [pack (ThresholdBLSSetupMatrix.wordWidth P) v,pk])
      [pack (ThresholdBLSSetupMatrix.wordWidth P) v,pk] (compact P (N:=N))=pack (k P) v := by
  rw [compact,ThresholdBLSMaskWords.eval_concat,List.map_ofFn]
  have part (i : Fin N) : ((pack (ThresholdBLSSetupMatrix.wordWidth P) v).drop (i.val*ThresholdBLSSetupMatrix.wordWidth P)).take (k P)=
      bits P (v i) := by
    have h := congrArg (List.take (k P)) (ThresholdGSFlatVector.slice (ThresholdBLSSetupMatrix.wordWidth P) v i)
    have le : k P≤ThresholdBLSSetupMatrix.wordWidth P := by unfold k ThresholdBLSSetupMatrix.wordWidth;omega
    simpa [List.take_take,Nat.min_eq_left le,bits,ModArith.take_toBits _ _ _ le] using h
  change (List.ofFn (fun i : Fin N => ((pack (ThresholdBLSSetupMatrix.wordWidth P) v).drop (i.val*ThresholdBLSSetupMatrix.wordWidth P)).take (k P))).flatten=_
  simp_rw [part]
  rfl

set_option maxHeartbeats 400000 in
theorem run (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))
    (m : ThresholdBLSSetupMatrix.Matrix P (N:=N) (d:=d)) (coeff : ∀ r i, (∑ j,m i j*r j)=offset P mat r i)
    (u : Fin d → F P) (a : F P) (t : ℕ) :
    (machine P m (slope P mat u) t).run (encodeTuple [P.val.g2 a.val])=
      (ThresholdBLSCoins.vector P t).map (fun r : Fin d → F P => encodeTuple [
        encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
        pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),P.val.g2 a.val]) := by
  let pk := P.val.g2 a.val
  let c := slope P mat u
  let vec := ThresholdBLSRowBatch.batch P N (pointSize P) (g2 P).M
  have w : pk.length=pointSize P := point_len ..
  have init := route_run [pointSize P] (tuple [.literal [],.reg 0]) [pk] (by simp [w])
  have first : (route [pointSize P] (tuple [.literal [],.reg 0])).M.run (encodeTuple [pk])=
      PMF.pure (MultiTapeTM.frame [] ++ encodeTuple [pk]) := by simpa [eval,encodeTuple_cons] using init
  have lim : (MultiTapeTM.frame ([] : W)++encodeTuple [pk]).length≤cap P := by simp [cap,bytes,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.length_frame,w]
  apply pipeline_run _ _ _ _ pk (ThresholdBLSCoins.vector P t)
    (fun r => pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r)) _ first lim
  · simpa only [coeff] using ThresholdBLSSetupMatrix.sample P m t []
  intro r
  let v := offset P mat r
  let ws := [pack (ThresholdBLSSetupMatrix.wordWidth P) v,pk]
  have lens : ws.map List.length=[ThresholdBLSSetupMatrix.wordWidth P*N,pointSize P] := by simp [ws,w]
  have arg : eval id (encodeTuple ws) ws (routeArgs P c)=
      encodeTuple [pack (k P) c,pk,pack (k P) v,P.val.encTwist P.val.gen2] := by
    simp [ws,routeArgs,eval,compact_run]
  have out := public_vector P mat u r a
  apply save_run _ _ ⟨vec,vec.cost,le_rfl⟩ ws _ lens
  rw [arg]
  exact out

def entry (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P)) (i : Fin N) (j : Fin d) :=
  mat i (0,fun l => if j=l then 1 else 0)

theorem entries (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P)) (r : Fin d → F P) (i : Fin N) :
    ∑ j, entry P mat i j*r j=offset P mat r i := by
  let unit := fun j : Fin d => ((0 : F P),fun l : Fin d => if j=l then (1 : F P) else 0)
  have decompose : (∑ j,r j • unit j)=(0,r) := by
    apply Prod.ext
    · change (LinearMap.fst (F P) (F P) (Fin d → F P)) (∑ j,r j • unit j)=0
      simp [map_sum,unit]
    · change (LinearMap.snd (F P) (F P) (Fin d → F P)) (∑ j,r j • unit j)=r
      rw [map_sum]
      funext l
      simp [unit,Finset.sum_apply,Pi.smul_apply,mul_ite]
  rw [offset,←decompose,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact mul_comm ..

theorem setup (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P))
    (u : Fin d → F P) (a : F P) (t : ℕ) :
    (machine P (entry P mat) (slope P mat u) t).run (encodeTuple [P.val.g2 a.val])=
      (ThresholdBLSCoins.vector P t).map (fun r : Fin d → F P => encodeTuple [
        encodeTuple (List.ofFn fun i => P.val.g2 (mat i (a,r+a • u)).val),
        pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),P.val.g2 a.val]) :=
  run P mat _ (entries P mat) u a t

end Foundations.ThresholdBLSSetupTape
