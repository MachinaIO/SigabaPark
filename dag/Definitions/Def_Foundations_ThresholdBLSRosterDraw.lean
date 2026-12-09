import Definitions.Def_Foundations_ThresholdBLSRosterSample

/-! Retain both the hidden fixed-width scalar tape and the framed public leak representation of a single independently sampled roster. -/
namespace Foundations.ThresholdBLSRosterDraw
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ThresholdBLSRowTape
open ThresholdBLSTwistPorts (pointSize point_len)
open RSAHashWires RSAHashStages ShamirRoot
variable (P : Certified.Params) (n : ℕ)

def pub (r : Fin n → F P) := encodeTuple (List.ofFn fun i => P.val.g2 (r i).val)
def wide (r : Fin n → F P) := PrimeShamirTapeSchemes.pack (ThresholdBLSSetupMatrix.wordWidth P) r
def narrow (r : Fin n → F P) := encodeTuple (List.ofFn fun i => bits P (r i))
def draw (pk : W) (r : Fin n → F P) := encodeTuple [pub P n r,wide P n r,pk,narrow P n r]
def layout := ThresholdBLSInstallTape.layout P n++[n*(2*k P+1)]
def writer := tuple [.reg 0,.reg 1,.reg 2,tuple (List.ofFn (fun i : Fin n => ThresholdBLSInstallTape.chunk P i))]
noncomputable def expand := route (ThresholdBLSInstallTape.layout P n) (writer P n)

theorem lens (pk : W) (r : Fin n → F P) (hp : pk.length=pointSize P) :
    [pub P n r,wide P n r,pk,narrow P n r].map List.length=layout P n := by
  have a := ThresholdBLSGroupTape.block_len (pointSize P) (List.ofFn fun i => P.val.g2 (r i).val)
    (by intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact point_len ..)
  have b := ThresholdBLSGroupTape.block_len (k P) (List.ofFn fun i => bits P (r i))
    (by intro x hx;obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact SigabaNeo.Lattices.Algo.length_toBits ..)
  simp [layout,ThresholdBLSInstallTape.layout,pub,wide,narrow,a,b,hp,PrimeShamirTapeSchemes.pack_length]

theorem expand_run (pk : W) (r : Fin n → F P) (hp : pk.length=pointSize P) :
    (expand P n).M.run (ThresholdBLSRosterSample.sample P n pk r)=PMF.pure (draw P n pk r) := by
  let ws := [pub P n r,wide P n r,pk]
  have ls : ws.map List.length=ThresholdBLSInstallTape.layout P n := by
    have h := congrArg (List.take 3) (lens P n pk r hp)
    simpa only [ws,List.map_cons,List.map_nil,layout,ThresholdBLSInstallTape.layout,List.cons_append,List.nil_append,List.take_succ_cons,List.take_zero] using h
  have ch (i : Fin n) : eval id (encodeTuple ws) ws (ThresholdBLSInstallTape.chunk P i)=bits P (r i) :=
    ThresholdBLSInstallTape.chunk_run ..
  apply (route_run _ (writer P n) ws ls).trans
  apply congrArg PMF.pure
  simp only [writer,eval_tuple,List.map_cons,List.map_nil,List.map_ofFn,Function.comp_def,ch]
  rfl

noncomputable def machine (t : ℕ) (A : Machine) (input : W) :=
  ((ThresholdBLSRosterSample.roster P n t).andThenLin (expand P n).M).andThenLin
    (ThresholdBLSSelectTape.machine A input (bytes (layout P n))).M

theorem law (t : ℕ) (A : Machine) (input : W) (a : F P) :
    (machine P n t A input).run (P.val.g2 a.val)=(A.run input).bind fun raw =>
      (ThresholdBLSCoins.vector P t).map (fun r => encodeTuple [raw,draw P n (P.val.g2 a.val) r]) := by
  let pk := P.val.g2 a.val
  have hp : pk.length=pointSize P := point_len ..
  have ext : ((ThresholdBLSRosterSample.roster P n t).andThenLin (expand P n).M).run pk=
      (ThresholdBLSCoins.vector P t).map (draw P n pk) := by
    rw [Machine.run_andThenLin,ThresholdBLSRosterSample.roster_run,PMF.bind_map,←PMF.bind_pure_comp]
    apply congrArg (PMF.bind _);funext r;exact expand_run P n _ _ hp
  have len (r : Fin n → F P) : (draw P n pk r).length=bytes (layout P n) := by rw [draw,enc_len,lens P n pk r hp]
  rw [machine,Machine.run_andThenLin,ext,PMF.bind_map]
  trans (ThresholdBLSCoins.vector P t).bind (fun r => (A.run input).map (fun raw => encodeTuple [raw,draw P n pk r]))
  · apply congrArg (PMF.bind _);funext r;exact ThresholdBLSSelectTape.run _ _ _ _ (len r)
  simpa only [←PMF.bind_pure_comp,Function.comp_def] using PMF.bind_comm (ThresholdBLSCoins.vector P t) (A.run input)
    (fun r raw => PMF.pure (encodeTuple [raw,draw P n pk r]))

end Foundations.ThresholdBLSRosterDraw
