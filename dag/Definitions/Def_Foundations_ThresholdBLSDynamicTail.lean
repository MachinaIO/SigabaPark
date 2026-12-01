import Definitions.Def_Foundations_ThresholdBLSExtractExtended
import Definitions.Def_Foundations_ThresholdBLSAccountFinish

/-! Assemble the final hash correction with one cap-sized physical extractor for all source roster lengths. -/
namespace Foundations.ThresholdBLSDynamicTail
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing Pairing ThresholdBLSLinear ShamirRoot
open Cascade.PacketRoute Cascade.PacketChain ThresholdBLSAccountWires

variable (P : Certified.Params) (N : ℕ) {n : ℕ}
noncomputable def correct (B : ℕ) := carry (args B) (fun L => ThresholdBLSExtractPad.machine P N L) pack
noncomputable def tail (B : ℕ) := chain (openSave B) fun n => chain (openFields n) (correct P N)

theorem correct_run (B : ℕ) (hn : n≤N) (a : Fin n → F P) (v : Fin n) (J : Finset (Fin n))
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
  unfold correct carry
  apply pure_chain _ _ _ _ pre
  intro hpre
  have fit : arg.length≤(args B).bound := (Cascade.PacketRoute.field_len [arg,m] arg (by simp)).trans hpre
  have localLaw := ThresholdBLSExtractExtended.extract P hn (args B).bound a v J t h sig ok included fit
  change (ThresholdBLSExtractPad.machine P N (args B).bound).M.run arg=PMF.pure sigv at localLaw
  have e := first_run (args B).bound (ThresholdBLSExtractPad.machine P N (args B).bound) arg [m] hpre
  rw [localLaw,PMF.pure_map] at e
  apply pure_chain _ _ _ _ e
  intro he
  exact pack_run _ sigv m he

theorem tail_run (B : ℕ) (hn : n≤N) (a : Fin n → F P) (v : Fin n) (J : Finset (Fin n))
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
  exact correct_run P N _ hn a v J t h m sig view ok included hf

end Foundations.ThresholdBLSDynamicTail
