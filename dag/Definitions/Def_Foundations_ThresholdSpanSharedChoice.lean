import Definitions.Def_Foundations_ThresholdSpanSolverStep

/-! Column tests over the saved matrix carry the recursive status and
solution through the postprocessing decision. -/
namespace Foundations.ThresholdSpanSharedChoice
open SigabaNeo Cslib SigabaNeo.Lattices.Algo CurveField ShamirRoot
open ThresholdSpanEliminate ThresholdSpanPackedRows
open ThresholdSpanRowBranch (flag offset)
open Cascade.PacketRoute Yao.PrepWriter GlueP
variable {q m n : ℕ} [Fact q.Prime]
def size (q m n : ℕ) := RSAHashStages.bytes [W q*cells m n,1,W q*n]
noncomputable def duplicate (q m : ℕ) (j : Fin (n+1)) :=
  let D := size q (m+1) n
  let arg := tuple [field D 1,field D 2,field D 3]
  route D [1,2,3] (tuple [arg,arg,flag q m j])
noncomputable def select (q m : ℕ) (j : Fin (n+1)) (yes no : Stage) := Cascade.PacketChain.chain (duplicate q m j)
  (fun C => Cascade.PacketBranch.stage C yes no)
theorem run (rs : Fin (m+1) → Row (ZMod q) n) (ok : Bool) (x : Fin n → ZMod q) (j : Fin (n+1)) (yes no : Stage) :
    (select q m j yes no).M.run (encodeTuple [data rs,[ok],PrimeShamirTapeSchemes.pack (W q) x]) =
      (if aug (rs 0) j≠0 then yes else no).M.run (encodeTuple [data rs,[ok],PrimeShamirTapeSchemes.pack (W q) x]) := by
  let a := encodeTuple [data rs,[ok],PrimeShamirTapeSchemes.pack (W q) x]
  let e := env (ld [1,2,3] [data rs,[ok],PrimeShamirTapeSchemes.pack (W q) x])
  let D := size q (m+1) n
  have fit : a.length≤D := by simp [a,D,size,RSAHashStages.enc_len,dims,data]
  have ep : e 1=data rs := by simp [e,env,port,ld,updApp]
  have e2 : e 2=[ok] := by simp [e,env,port,ld,updApp]
  have e3 : e 3=PrimeShamirTapeSchemes.pack (W q) x := by simp [e,env,port,ld,updApp]
  let jj := ThresholdSpanMatrixPass.slot (0 : Fin (m+1)) j
  have sel : ((e 1).drop (offset q m j)).take (W q)=word q (aug (rs 0) j).val := by
    rw [ep]
    exact lookup rs [data rs] 0 rfl 0 j
  have cut := (List.take_append_drop (W q) ((e 1).drop (offset q m j))).symm
  rw [sel] at cut
  have scan := ThresholdSpanPivotSearch.scanned [] (lit [true]) e (word q (aug (rs 0) j).val) _ _ cut
  have small : q≤2^(W q) := by have := Nat.lt_size_self q;change q≤2^(q.size+1);rw [pow_succ];omega
  simp only [word,AdditivePad.word,length_toBits,ThresholdSpanPivotSearch.nonzero _ small,lit] at scan
  change (ThresholdSpanPivotSearch.scan [] (lit [true]) (W q) (offset q m j)).value e=(if aug (rs 0) j≠0 then [] else [true]) at scan
  have du := route_run D [1,2,3] [data rs,[ok],PrimeShamirTapeSchemes.pack (W q) x] (tuple [tuple [field D 1,field D 2,field D 3],tuple [field D 1,field D 2,field D 3],flag q m j]) (by unfold Reserved;decide) (by decide) (by decide) rfl fit
  change _=PMF.pure ((tuple _).value e) at du
  have room (v) (hv : v∈[data rs,[ok],PrimeShamirTapeSchemes.pack (W q) x]) := (field_len _ _ hv).trans fit
  simp only [value_tuple,List.map_cons,List.map_nil,field,slice,ep,e2,e3,List.take_of_length_le (room _ (List.Mem.head _)),List.take_of_length_le (room [ok] (by simp)),List.take_of_length_le (room (PrimeShamirTapeSchemes.pack (W q) x) (by simp)),List.drop_zero,flag,scan] at du
  apply Cascade.PacketChain.pure_chain _ _ _ _ du
  intro cap
  rw [Cascade.PacketBranch.run_stage _ _ _ _ _ _ cap]
  by_cases nz : aug (rs 0) j≠0 <;> simp_all
end Foundations.ThresholdSpanSharedChoice
