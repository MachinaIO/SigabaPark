import Definitions.Def_Foundations_ThresholdBLSInstallTape
import Definitions.Def_Foundations_ThresholdBLSAccountSource
import Definitions.Def_Foundations_ThresholdBLSExtractTape

/-! A roster with a designated victim uses the challenge in exactly one slot
and independent bounded fair-bit draws in the remaining slots. -/
namespace Foundations.ThresholdBLSAccountSetup
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing Pairing
open ThresholdBLSLinear ThresholdBLSRowTape ThresholdBLSEmbedding
open ThresholdBLSTwistPorts (pointSize point_len)
open PrimeShamirTapeSchemes (pack)
open RSAHashWires RSAHashStages ShamirRoot
variable (P : Certified.Params) {n : ℕ}

def matrix (v : Fin (n+1)) : Fin (n+1) → ThresholdSpanSharing.Form (F P) (Fin n → F P) :=
  v.insertNth (α:=fun _ => ThresholdSpanSharing.Form (F P) (Fin n → F P)) (LinearMap.fst ..)
    (fun j => (LinearMap.proj j).comp (LinearMap.snd ..))

theorem value (v : Fin (n+1)) (a : F P) (r : Fin n → F P) (i : Fin (n+1)) :
    matrix P v i (a,r)=v.insertNth (α:=fun _ => F P) a r i := by
  induction i using Fin.succAboveCases v <;> simp [matrix]

theorem widths : ThresholdBLSSetupMatrix.wordWidth P=ThresholdBLSExtractTape.w P := by
  have hpos : P.val.q≠0 := (Fact.out : P.val.q.Prime).ne_zero
  have lo := (Nat.log2_lt hpos).2 (Nat.lt_size_self P.val.q)
  have hi := Nat.size_le.2 (Nat.lt_log2_self (n:=P.val.q))
  unfold ThresholdBLSSetupMatrix.wordWidth ThresholdBLSExtractTape.w AdditivePad.width
  omega

def args (state : W) := tuple [.literal [],.reg 1,tuple [.literal state,.reg 0,
  tuple (List.ofFn (fun i : Fin (n+1) => ThresholdBLSInstallTape.chunk P i))]]

noncomputable def machine (v : Fin (n+1)) (state : W) (t : ℕ) :=
  ((routeN (pointSize P) [] (.framed .input)).M.andThenLin
    (ThresholdBLSSetupTape.machine P (ThresholdBLSSetupTape.entry P (matrix P v)) (slope P (matrix P v) 0) t)).andThenLin
    (route (ThresholdBLSInstallTape.layout P (n+1)) (args P (n:=n) state)).M

def record (state : W) (v : Fin (n+1)) (a : F P) (r : Fin n → F P) :=
  let keys := v.insertNth (α:=fun _ => F P) a r
  let rest := v.insertNth (α:=fun _ => F P) 0 r
  encodeTuple [[],SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) rest,
    encodeTuple [state,encodeTuple (List.ofFn (fun i => P.val.g2 (keys i).val)),encodeTuple (List.ofFn (fun i => bits P (rest i)))]]

theorem run (v : Fin (n+1)) (state : W) (t : ℕ) (a : F P) :
    (machine P v state t).run (P.val.g2 a.val)=(ThresholdBLSCoins.vector P t).map (record P state v a) := by
  let pk := P.val.g2 a.val
  have len : pk.length=pointSize P := point_len ..
  have frame : (routeN (pointSize P) [] (.framed .input)).M.run pk=PMF.pure (encodeTuple [pk]) := by
    rw [routeN,routing _ _ _ _ len]
    simp [eval,frame_id,encodeTuple_cons,encodeTuple_nil]
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,frame,PMF.pure_bind,ThresholdBLSSetupTape.setup,PMF.bind_map]
  conv_rhs => rw [←PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext r
  let rest := v.insertNth (α:=fun _ => F P) 0 r
  let pub := fun i => P.val.g2 ((v.insertNth (α:=fun _ => F P) a r) i).val
  let ws := [encodeTuple (List.ofFn pub),pack (ThresholdBLSSetupMatrix.wordWidth P) rest,pk]
  have each (i : Fin (n+1)) : (pub i).length=pointSize P := point_len ..
  have pubLen : (encodeTuple (List.ofFn pub)).length=(n+1)*(2*pointSize P+1) := by
    simp [GGM.length_encodeTuple',Function.comp_def,each,Nat.mul_comm] <;> ring
  have ls : ws.map List.length=ThresholdBLSInstallTape.layout P (n+1) := by
    simp only [ws,ThresholdBLSInstallTape.layout,List.map_cons,List.map_nil,pubLen,len,PrimeShamirTapeSchemes.pack_length]
  have ro : offset P (matrix P v) r=rest := by funext i;exact value P v 0 r i
  have pkv : (fun i => P.val.g2 ((matrix P v i) (a,r+a • 0)).val)=pub := by
    funext i;simp only [smul_zero,add_zero,value,pub]
  simp only [Function.comp_apply,pkv,ro]
  refine (route_run _ _ ws ls).trans (congrArg PMF.pure ?_)
  simp only [args,eval_tuple,List.map_cons,List.map_nil,eval,List.map_id_fun,List.map_id,List.map_ofFn,Function.comp_def]
  have ch (i : Fin (n+1)) : eval id (encodeTuple ws) ws (ThresholdBLSInstallTape.chunk P i)=bits P (rest i) :=
    ThresholdBLSInstallTape.chunk_run ..
  simp_rw [ch]
  change encodeTuple [[],pack (ThresholdBLSSetupMatrix.wordWidth P) rest,_]=_
  rw [widths]
  rfl

end Foundations.ThresholdBLSAccountSetup
