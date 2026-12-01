import Definitions.Def_Foundations_ThresholdBLSInstalled
import Definitions.Def_Foundations_ThresholdBLSSetupTape
import Definitions.Def_Foundations_ThresholdBLSSource

/-! Compile an installation for fixed public parameters and a selected coalition:
private offsets are retained by the relay while the attacker receives only its chosen shares. -/
namespace Foundations.ThresholdBLSInstallTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSEmbedding
open ThresholdBLSTwistPorts (pointSize point_len)
open PrimeShamirTapeSchemes (pack)
open RSAHashWires RSAHashStages ShamirRoot
variable (P : Certified.Params) {N d : ℕ}

def chunk (i : Fin N) := Expr.take (k P) (.drop (i.val*ThresholdBLSSetupMatrix.wordWidth P) (.reg 1))
def layout (N : ℕ) := [N*(2*pointSize P+1),ThresholdBLSSetupMatrix.wordWidth P*N,pointSize P]
def args (c : Fin N → F P) (J : Finset (Fin N)) (state : W) :=
  let all := ThresholdBLSMaskWords.concat (List.ofFn fun i : Fin N => chunk P i)
  let disclosed := tuple (List.ofFn fun i : Fin N => if i∈J then chunk P i else .literal [])
  tuple [.literal (pack (k P) c),all,tuple [.literal state,.reg 2,.reg 0,disclosed]]

noncomputable def machine (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P)) (u : Fin d → F P)
    (J : Finset (Fin N)) (state : W) (t : ℕ) :=
  ((routeN (pointSize P) [] (.framed .input)).M.andThenLin
    (ThresholdBLSSetupTape.machine P (ThresholdBLSSetupTape.entry P mat) (slope P mat u) t)).andThenLin
    (route (layout P N) (args P (slope P mat u) J state)).M

theorem chunk_run (pub pk : W) (r : Fin N → F P) (i : Fin N) :
    let ws := [pub,pack (ThresholdBLSSetupMatrix.wordWidth P) r,pk]
    eval id (encodeTuple ws) ws (chunk P i)=bits P (r i) := by
  have h := congrArg (List.take (k P)) (ThresholdGSFlatVector.slice (ThresholdBLSSetupMatrix.wordWidth P) r i)
  have le : k P≤ThresholdBLSSetupMatrix.wordWidth P := by unfold k ThresholdBLSSetupMatrix.wordWidth;omega
  simpa [chunk,eval,List.take_take,Nat.min_eq_left le,bits,ModArith.take_toBits _ _ _ le] using h

theorem args_run (c a : Fin N → F P) (pub : Fin N → W) (pk state : W) (J : Finset (Fin N)) :
    let ws := [encodeTuple (List.ofFn pub),pack (ThresholdBLSSetupMatrix.wordWidth P) a,pk]
    eval id (encodeTuple ws) ws (args P c J state)=encodeTuple [pack (k P) c,pack (k P) a,
      ThresholdBLSSource.view P state pk J pub (fun j => a j)] := by
  let ws := [encodeTuple (List.ofFn pub),pack (ThresholdBLSSetupMatrix.wordWidth P) a,pk]
  have select (i : Fin N) : eval id (encodeTuple ws) ws
      (if i∈J then chunk P i else .literal [])=(if i∈J then bits P (a i) else []) := by
    by_cases hi : i∈J
    · simpa only [if_pos hi] using chunk_run P _ _ a i
    · simp [hi,eval]
  change eval id (encodeTuple ws) ws _=_
  simp only [args,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id_fun,List.map_id,
    ThresholdBLSMaskWords.eval_concat,List.map_ofFn,Function.comp_def,select]
  have each (i : Fin N) : eval id (encodeTuple ws) ws (chunk P i)=bits P (a i) := chunk_run ..
  simp_rw [each]
  rfl

theorem run (mat : Fin N → ThresholdSpanSharing.Form (F P) (Fin d → F P)) (u : Fin d → F P)
    (J : Finset (Fin N)) (state : W) (t : ℕ) (a : F P) :
    (machine P mat u J state t).run (P.val.g2 a.val)=
      (ThresholdBLSCoins.vector P t).map (fun r => ThresholdBLSLocal.privateRecord P mat u r
        (ThresholdBLSSource.view P state (P.val.g2 a.val) J (fun i => P.val.g2 (mat i (a,r+a • u)).val)
          (fun j => offset P mat r j))) := by
  let pk := P.val.g2 a.val
  have len : pk.length=pointSize P := point_len ..
  have frame : (routeN (pointSize P) [] (.framed .input)).M.run pk=PMF.pure (encodeTuple [pk]) := by
    rw [routeN,routing _ _ _ _ len]
    simp [eval,frame_id,encodeTuple_cons,encodeTuple_nil]
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,frame,PMF.pure_bind,ThresholdBLSSetupTape.setup,PMF.bind_map]
  conv_rhs => rw [←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  let pub := fun i => P.val.g2 (mat i (a,r+a • u)).val
  have each (i : Fin N) : (pub i).length=pointSize P := point_len ..
  have pubLen : (encodeTuple (List.ofFn pub)).length=N*(2*pointSize P+1) := by
    simp [GGM.length_encodeTuple',Function.comp_def,each,Nat.mul_comm]
  let ws := [encodeTuple (List.ofFn pub),pack (ThresholdBLSSetupMatrix.wordWidth P) (offset P mat r),pk]
  have ls : ws.map List.length=layout P N := by simp [ws,layout,pubLen,len]
  exact (route_run _ _ ws ls).trans (congrArg PMF.pure (args_run P _ _ pub pk state J))

end Foundations.ThresholdBLSInstallTape
