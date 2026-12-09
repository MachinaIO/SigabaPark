import Definitions.Def_Foundations_PKEHeaderGuard

/-! Stage a valid authenticated-header encryption request for host channel zero,
retaining the chosen header on a private tape for the recording phase. -/
namespace Foundations.PKE.HeaderEncCall
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib ElGamalM EtMR GlueP GGMHM
open HeaderDriver HeaderGate
open AuthenticatedHeader (Log pack)
def request (m v d : Word) := encodeTuple [pack d m,pack d v]
def staged (st d req : Word) (C : ℕ) : Store 42 :=
  Function.update (Function.update (lv [] st) 19 d) 36 (MultiTapeTM.frame req++List.replicate C true)

def pre (Q C : ℕ) : Prog 42 :=
  .prim (.copy 14 39) ⨾ rdN 17 14 16 (Q+1) ⨾ rdN 18 14 16 (Q+1) ⨾ rdN 19 14 16 (Q+1) ⨾
  .prim (.copy 20 19) ⨾ .prim (.copy 21 19) ⨾ mvL 20 17 Q ⨾ mvL 21 18 Q ⨾
  frmN 24 20 (2*Q) ⨾ frmN 24 21 (2*Q) ⨾ frmN 36 24 (8*Q+2) ⨾
  NumberKit.emitW 36 (List.replicate C true) ⨾ keepP [2,19,36]

theorem pre_law (Q C : ℕ) (st m v d : Word) (hm : m.length≤Q) (hv : v.length≤Q) (hd : d.length≤Q) :
    (pre Q C).run (HeaderGate.guarded (encodeTuple [m,v,d]) st true) = staged st d (request m v d) C := by
  let s := HeaderGate.guarded (encodeTuple [m,v,d]) st true
  have h0 (i : Fin 42) (h2 : i≠2) (h29 : i≠29) (h39 : i≠39) : s i=[] := by
    simp [s,HeaderGate.guarded,input,lv,h2,h29,h39]
  have h39 : s 39=encodeTuple [m,v,d] := by simp [s,HeaderGate.guarded,input]
  have h2 : s 2=st := by simp [s,HeaderGate.guarded,input,lv]
  change (pre Q C).run s=_
  simp only [pre,run_seq,run_prim,Prim.apply]
  rw [run_rdN (o:=17) (x:=14) (d:=16) (by decide) (by decide) (by decide) m (encodeTuple [v,d]) _ _
    (by simp [h39,encodeTuple_cons]) (by simp [h0 16 (by decide) (by decide) (by decide)]) (by omega),
    run_rdN (o:=18) (x:=14) (d:=16) (by decide) (by decide) (by decide) v (encodeTuple [d]) _ _
    (by simp [encodeTuple_cons]) (by simp [h0 16 (by decide) (by decide) (by decide)]) (by omega),
    run_rdN (o:=19) (x:=14) (d:=16) (by decide) (by decide) (by decide) d [] _ _
    (by simp [encodeTuple_cons,encodeTuple_nil]) (by simp [h0 16 (by decide) (by decide) (by decide)]) (by omega)]
  have h17 := h0 17 (by decide) (by decide) (by decide)
  have h18 := h0 18 (by decide) (by decide) (by decide)
  have h19 := h0 19 (by decide) (by decide) (by decide)
  have h24 := h0 24 (by decide) (by decide) (by decide)
  have h36 := h0 36 (by decide) (by decide) (by decide)
  rw [run_mvL (i:=20) (j:=17) (by decide),run_mvL (i:=21) (j:=18) (by decide),
    run_frmN (o:=24) (a:=20) (by decide) _ _ (by simp [h17,h19,List.take_of_length_le hm];omega),
    run_frmN (o:=24) (a:=21) (by decide) _ _ (by simp [h18,h19,List.take_of_length_le hv];omega),
    run_frmN (o:=36) (a:=24) (by decide) _ _ (by simp [h17,h18,h19,h24,List.take_of_length_le hm,
          List.take_of_length_le hv,length_frame];omega),NumberKit.run_emitW]
  funext i
  rw [run_keepP]
  by_cases h : i∈([2,19,36] : List (Fin 42))
  · rw [if_pos h]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      simp [staged,lv,h2,h17,h18,h19,h24,h36,request,pack,encodeTuple_cons,encodeTuple_nil,
        List.take_of_length_le hm,List.take_of_length_le hv]
  · rw [if_neg h]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    simp [staged,lv,h.1,h.2.1,h.2.2]


theorem pre_flags (Q C : ℕ) : (pre Q C).LoopFree ∧ (pre Q C).CoinFree :=
  ⟨⟨trivial,lf_rdN ..,lf_rdN ..,lf_rdN ..,trivial,trivial,lf_mvL ..,lf_mvL ..,lf_frmN ..,lf_frmN ..,
    lf_frmN ..,DHM.lf_emitW ..,lf_keepP _⟩,
   cf_seq2 rfl (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_rdN ..) (cf_seq2 (cf_rdN ..) (cf_seq2 rfl
     (cf_seq2 rfl (cf_seq2 (cf_mvL ..) (cf_seq2 (cf_mvL ..) (cf_seq2 (cf_frmN ..)
       (cf_seq2 (cf_frmN ..) (cf_seq2 (cf_frmN ..) (cf_seq2 (NumberKit.coinFree_emitW ..) (cf_keepP _))))))))))))⟩

end Foundations.PKE.HeaderEncCall
