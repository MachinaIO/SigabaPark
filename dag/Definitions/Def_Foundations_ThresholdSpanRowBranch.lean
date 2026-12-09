import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_ThresholdSpanPackedRows
import Definitions.Def_Foundations_ThresholdSpanPivotSearch

/-! A clocked conditional on any entry of the first packed equation, with
both branches receiving the identical augmented system. -/
namespace Foundations.ThresholdSpanRowBranch
open SigabaNeo Cslib SigabaNeo.Lattices.Algo CurveField ShamirRoot
open ThresholdSpanEliminate ThresholdSpanPackedRows
open Cascade.PacketRoute Yao.PrepWriter GlueP
variable {q m n : ℕ} [Fact q.Prime]
def size (q m n : ℕ) := RSAHashStages.bytes (dims q m n)
def offset (q m : ℕ) (j : Fin (n+1)) := (ThresholdSpanMatrixPass.slot (0 : Fin (m+1)) j).val*W q
def flag (q m : ℕ) (j : Fin (n+1)) := ThresholdSpanPivotSearch.scan [] (lit [true]) (W q) (offset q m j)
noncomputable def duplicate (q m : ℕ) (j : Fin (n+1)) :=
  let D := size q (m+1) n
  let arg := tuple [field D 1]
  route D [1] (tuple [arg,arg,flag q m j])
noncomputable def select (q m : ℕ) (j : Fin (n+1)) (yes no : Stage) := Cascade.PacketChain.chain (duplicate q m j)
  (fun C => Cascade.PacketBranch.stage C yes no)
theorem run (rs : Fin (m+1) → Row (ZMod q) n) (j : Fin (n+1)) (yes no : Stage) :
    (select q m j yes no).M.run (encodeTuple [data rs]) =
      (if aug (rs 0) j≠0 then yes else no).M.run (encodeTuple [data rs]) := by
  let a := encodeTuple [data rs]
  let e := env (ld [1] [data rs])
  let D := size q (m+1) n
  have fit : a.length≤D := by simp [a,D,size,RSAHashStages.enc_len,dims,data]
  have ep : e 1=data rs := by simp [e,env,port,ld,updApp]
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
  have du := route_run D [1] [data rs] (tuple [tuple [field D 1],tuple [field D 1],flag q m j]) (by unfold Reserved;decide) (by decide) (by decide) rfl fit
  change _=PMF.pure ((tuple _).value e) at du
  have room := (field_len [data rs] (data rs) (List.Mem.head _)).trans fit
  simp only [value_tuple,List.map_cons,List.map_nil,field,slice,ep,List.take_of_length_le room,List.drop_zero,flag,scan] at du
  apply Cascade.PacketChain.pure_chain _ _ _ _ du
  intro cap
  rw [Cascade.PacketBranch.run_stage _ _ _ _ _ _ cap]
  by_cases nz : aug (rs 0) j≠0 <;> simp_all
end Foundations.ThresholdSpanRowBranch
