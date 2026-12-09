import Definitions.Def_Foundations_ThresholdCCAIngress
import Definitions.Def_Foundations_ThresholdCCAOpenResume

/-! # Extracting the target ciphertext from a validated threshold opening request -/
namespace Foundations.ThresholdCCAOpenRequest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM
open GenericThresholdSig (Word)
open GenericThresholdSig.SelectTape (select state select_run)
open GenericThresholdDecC.VectorGuard (check)
open GenericThresholdDecC.Adaptive (part)

def jobs : List ThresholdPacketWiring.Wire := [⟨41,[3,23,7,1]⟩]
def code (B n j : ℕ) : Prog 42 :=
  .prim (.copy 3 2) ⨾ rdL 2 39 (B+1) [5,7] ⨾ .prim (.copy 20 5) ⨾ putW 21 (unary j) ⨾
    select B n ⨾ ThresholdPacketWiring.code (100*(B+1)) jobs
noncomputable def machine (B n j : ℕ) := parseM [1,2] (code B n j) (B+1) (4*B+2)

theorem shape (B n j : ℕ) : (code B n j).LoopFree ∧ (code B n j).CoinFree := by
  obtain ⟨lf,cf,_⟩ := ThresholdPacketWiring.shape (100*(B+1)) jobs
  obtain ⟨ls,cs⟩ := GenericThresholdSig.SelectTape.skip_shape B n
  have a := cf_rdL (2:Fin 42) 39 (B+1) [5,7]
  have p := coinFree_putW (21:Fin 42) (unary j)
  have r := cf_rdN (23:Fin 42) 20 39 (B+1)
  constructor
  · simp [code,select,LoopFree,lf,ls,lf_rdL,lf_rdN,loopFree_putW]
  · simp only [CoinFree] at *
    simp [code,select,coinFreeB, *]

theorem law (p : ThresholdDec.Params) (B b : ℕ) (j : Fin p.n) (st c d : Word)
    (valid : check p.n b c=true) (hs : st.length≤B) (hq : (encodeTuple [c,d]).length≤B) :
    (machine B p.n j).run (encodeTuple [st,encodeTuple [c,d]]) =
      PMF.pure (encodeTuple [encodeTuple [c,d],part p b c j,d,st]) := by
  obtain ⟨xs,hn,hx,rfl⟩ := (GenericThresholdDecC.VectorGuard.accepts ..).mp valid
  let i : Fin xs.length := ⟨j.val,by rw [hn];exact j.isLt⟩
  let c := encodeTuple xs
  let q := encodeTuple [c,d]
  have lengths : c.length≤B ∧ d.length≤B := by
    change (encodeTuple [c,d]).length≤B at hq
    simp [GGM.length_encodeTuple'] at hq;omega
  have fields : ∀ x∈xs,x.length≤B := by
    intro x h
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
    have h := lengths.1
    simp [c,encodeTuple_append',encodeTuple_cons,MultiTapeTM.length_frame] at h
    omega
  have selected : part p b c j=xs[i] := by
    unfold GenericThresholdDecC.Adaptive.part
    have eqn : GenericThresholdSig.ShareTape.parts b p.n c=xs := hn ▸ GenericThresholdSig.ShareTape.parts_valid b xs hx
    rw [eqn]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,i]
  let s : Store 42 := updApp (Function.update (ld [1,2] [st,q]) 3 q) [5,7] [c,d]
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by change q.length≤B at hq;intro w h;change w∈[st,q] at h;simp at h;rcases h with rfl|rfl <;> omega)
    (by change (encodeTuple [st,q]).length≤_;change q.length≤B at hq;simp [GGM.length_encodeTuple'];omega)]
  simp only [code,run_seq,run_prim,Prim.apply,run_putW]
  rw [run_rdL (x:=2) (d:=39) (by decide) (B+1) [5,7] [c,d] [] _ rfl (by decide) (by decide)
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> omega) (by simp [c,ld,updApp]) (by simp [ld,updApp])]
  let t : Store 42 := Function.update s 2 []
  change _ = PMF.pure (encodeTuple [q,part p b c j,d,st])
  have useSelect := select_run B p.n t xs i hn.le (by simp [t,s,updApp,ld]) (by simp [t,s,updApp,ld])
    (by simp [t,s,updApp,ld]) fields
  change PMF.pure ((ThresholdPacketWiring.code _ jobs).run ((select B p.n).run (state t xs i)) 41)=_
  rw [useSelect,ThresholdPacketWiring.run_code _ _ _ (by simp [jobs,ThresholdPacketWiring.Safe]) (by simp [state,t,s,ld,updApp]),selected]
  · rfl
  · have w := fields xs[i] (List.getElem_mem ..)
    change q.length≤B at hq
    simp [jobs,ThresholdPacketWiring.Fits,state,t,s,ld,updApp,q,GGM.length_encodeTuple'] at *
    omega

theorem cost (B n j : ℕ) : (machine B n j).cost≤KM*(100000*(B+j+1)+n*(8*(B+1)+6))^2 := by
  apply (cost_parseM_le [1,2] (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [code,select,pcount,pcount_rdL,pcount_rdN,pcount_putW,unary,GenericThresholdSig.SelectTape.skip_count,
    (ThresholdPacketWiring.shape ..).2.2,ThresholdPacketWiring.count,jobs];omega

end Foundations.ThresholdCCAOpenRequest
