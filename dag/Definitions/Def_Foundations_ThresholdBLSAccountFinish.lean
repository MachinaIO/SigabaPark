import Definitions.Def_Foundations_ThresholdBLSAccountWires

/-! Compile the terminal transaction on arbitrary raw candidate words and prove its result on accepted accountable signatures. -/
namespace Foundations.ThresholdBLSAccountFinish
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ShamirRoot
open Cascade.PacketRoute Cascade.PacketChain
open ThresholdBLSAccountWires

noncomputable def head (B : ℕ) := chain (save B) (fun n => first n (message B))
theorem head_run (B : ℕ) (st raw : W) (h : (encodeTuple [st,raw]).length≤B) :
    (head B).M.run (encodeTuple [st,raw])=((message B).M.run raw).map
      (fun m => encodeTuple [m,encodeTuple [encodeTuple [raw,st],[]]]) := by
  apply pure_chain _ _ _ _ (save_run _ _ _ h)
  exact fun hl => first_run _ _ _ _ hl

variable (P : Certified.Params) (N : ℕ)
noncomputable def correct (B : ℕ) := carry (args B) (fun _ => ThresholdBLSExtractTape.machine P N) pack
noncomputable def tail (B : ℕ) := chain (openSave B) fun n => chain (openFields n) (correct P N)

theorem correct_run (B : ℕ) (a : Fin N → F P) (v : Fin N) (J : Finset (Fin N))
    (t : ℕ) (h : F P) (m sig view : W)
    (ok : ThresholdBLSAccountable.accepts P (fun j => BLSAggregateROM.key P (scalar P (a j))) h t J sig)
    (included : v∈J) :
    let bs := List.ofFn fun i => decide (i∈J)
    let other := SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) (ThresholdBLSFraming.leak P v a)
    let ws := [m,bs,sig,[],other,view,encode P h]
    (encodeTuple ws).length≤B → (correct P N B).M.run (encodeTuple ws)=PMF.pure (encodeTuple [m,sign P (a v) h]) := by
  intro bs other ws hl
  let sigv := sign P (a v) h
  let arg := encodeTuple [other,bs,encode P h,sig]
  have pre := args_run B m bs sig [] other view _ hl
  have localLaw : (ThresholdBLSExtractTape.machine P N).M.run arg=PMF.pure sigv :=
    ThresholdBLSExtractLaw.extract P a v J t h sig ok included
  unfold correct carry
  apply pure_chain _ _ _ _ pre
  intro hpre
  have e := first_run (args B).bound (ThresholdBLSExtractTape.machine P N) arg [m] hpre
  rw [localLaw,PMF.pure_map] at e
  apply pure_chain _ _ _ _ e
  intro he
  exact pack_run _ sigv m he

theorem tail_run (B : ℕ) (a : Fin N → F P) (v : Fin N) (J : Finset (Fin N))
    (t : ℕ) (h : F P) (m sig view : W)
    (ok : ThresholdBLSAccountable.accepts P (fun j => BLSAggregateROM.key P (scalar P (a j))) h t J sig)
    (included : v∈J) :
    let raw := encodeTuple [m,List.ofFn (fun i => decide (i∈J)),sig]
    let st := encodeTuple [[],SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) (ThresholdBLSFraming.leak P v a),view]
    let packet := encodeTuple [encode P h,encodeTuple [raw,st]]
    packet.length≤B → (tail P N B).M.run packet=PMF.pure (encodeTuple [m,sign P (a v) h]) := by
  intro raw st packet hl
  unfold tail
  apply pure_chain _ _ _ _ (openSave_run B _ _ hl)
  intro hpre
  have flat : encodeTuple [raw,st]++encodeTuple [encode P h]=encodeTuple [raw,st,encode P h] := by
    simp [encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [flat] at hpre ⊢
  apply pure_chain _ _ _ _ (openFields_run _ _ _ _ hpre)
  intro hf
  have eq : raw++(st++encodeTuple [encode P h])=encodeTuple [m,List.ofFn (fun i => decide (i∈J)),sig,[],
      SubsetSumVerifyTape.weights (ThresholdBLSExtractTape.w P) (ThresholdBLSFraming.leak P v a),view,encode P h] := by
    simp [raw,st,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  rw [eq] at hf ⊢
  exact correct_run P N _ a v J t h m sig view ok included hf

end Foundations.ThresholdBLSAccountFinish
