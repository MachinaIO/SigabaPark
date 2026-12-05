import Definitions.Def_Foundations_ThresholdBLSPadMask
import Definitions.Def_Foundations_ThresholdBLSAccountCandidate
import Definitions.Def_Foundations_Cascade_PacketChain

/-! Canonical candidates from a runtime-sized roster can be submitted to a cap-sized extractor by extending the signer bitmap. -/
namespace Foundations.ThresholdBLSCandidatePad
open SigabaNeo Cslib GlueP Cascade.PacketRoute Cascade.PacketChain ShamirRoot Yao.PrepWriter

def fieldsW (B : ℕ) := tuple [field B 2,field B 1,field B 3]
noncomputable def swap (B : ℕ) := route B [1,2,3] (fieldsW B)
theorem swap_run (B : ℕ) (m bits sig : Word) (h : (encodeTuple [m,bits,sig]).length≤B) :
    (swap B).M.run (encodeTuple [m,bits,sig])=PMF.pure (encodeTuple [bits,m,sig]) := by
  rw [swap,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl h]
  have h_m := (field_len [m,bits,sig] m (by simp)).trans h
  have h_bits := (field_len [m,bits,sig] bits (by simp)).trans h
  have h_sig := (field_len [m,bits,sig] sig (by simp)).trans h
  simp (config:={decide:=true}) [fieldsW,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,Function.update_apply,List.take_of_length_le,h_m,h_bits,h_sig]

noncomputable def machine (cap B : ℕ) := carry (swap B) (fun _ => ThresholdBLSPadMask.machine cap) swap

theorem run (cap B : ℕ) (m bits sig : Word) (h : (encodeTuple [m,bits,sig]).length≤B) (hm : bits.length≤cap) :
    (machine cap B).M.run (encodeTuple [m,bits,sig])=PMF.pure (encodeTuple [m,ThresholdBLSPadMask.padded cap bits,sig]) := by
  apply pure_carry _ _ _ _ bits _ [m,sig] (swap_run B _ _ _ h)
  · intro _; exact ThresholdBLSPadMask.run cap bits hm
  · intro hl; exact swap_run _ _ _ _ hl

theorem embedding {n cap : ℕ} (hn : n≤cap) (B : ℕ) (m sig : Word) (J : Finset (Fin n))
    (h : (encodeTuple [m,List.ofFn (fun i : Fin n => decide (i∈J)),sig]).length≤B) :
    (machine cap B).M.run (encodeTuple [m,List.ofFn (fun i : Fin n => decide (i∈J)),sig])=PMF.pure
      (encodeTuple [m,List.ofFn (fun i : Fin cap => decide (i∈J.map (Fin.castLEEmb hn))),sig]) := by
  rw [run _ _ _ _ _ h (by simpa using hn),ThresholdBLSPadMask.exact_mask hn]

end Foundations.ThresholdBLSCandidatePad
