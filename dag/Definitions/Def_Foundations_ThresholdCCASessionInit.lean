import Definitions.Def_Foundations_ThresholdSessionInit
import Definitions.Def_Foundations_ThresholdCCAIngress

/-! # Canonical target public key insertion, including malformed initialization calls -/
namespace Foundations.ThresholdCCASessionInit
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GGMHM ElGamalM EtMR
open GenericThresholdSig (Word)
open ThresholdSetupPacket (table fresh)

def field (q : Word) := unframe (dropFrame q)
def embedded (pre post q : Word) := pre++frame (field q)++post

def code (T : ℕ) (pre post : Word) : Prog 42 :=
  .prim (.copy 3 0) ⨾ rdN 5 3 39 (T+1) ⨾ rdN 6 3 39 (T+1) ⨾ putW 2 (true::pre) ⨾
    frmN 2 6 T ⨾ NumberKit.emitW 2 post ⨾ clrs [3,5,6]

private theorem size_field : ∀ q : Word,(unframe q).length≤q.length
  | true::_::q => by have := size_field q;simp only [unframe,List.length_cons];omega
  | [] | [true] | false::_ => by simp [unframe]

theorem width (q : Word) : (field q).length≤q.length := (size_field _).trans (HashSignS.length_dropFrame_le q)

theorem run (T : ℕ) (pre post q st : Word) (hq : q.length≤T) :
    (code T pre post).run (table q [] st) = table q [] (fresh (embedded pre post q)) := by
  have hw := width q
  have rest := HashSignS.length_dropFrame_le q
  simp only [code,run_seq,run_prim,Prim.apply,run_putW]
  rw [HashSignS.run_rdN_gen (o:=5) (x:=3) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [table,Inline.layout]) (by simp [table,Inline.layout];omega),
    HashSignS.run_rdN_gen (o:=6) (x:=3) (d:=39) (by decide) (by decide) (by decide) _ _
    (by simp [table,Inline.layout]) (by simp [table,Inline.layout];omega),run_frmN (by decide) _ _
    (by simp [table,Inline.layout];change (field q).length≤T;omega),NumberKit.run_emitW]
  funext i
  rw [run_clrs]
  fin_cases i <;> simp [table,Inline.layout,field,embedded,fresh,List.append_assoc]

theorem valid (a b : List Word) (q : Word) :
    embedded (encodeTuple a) (encodeTuple b) q=encodeTuple (a++field q::b) := by
  simp [embedded,encodeTuple_append',encodeTuple_cons,List.append_assoc]

theorem supported (a b : List GenericThresholdSig.Key) (params vk : Word) :
    embedded (encodeTuple (a.map Prod.fst)) (encodeTuple (b.map Prod.fst)) (encodeTuple [params,vk])=
    GenericThresholdSig.Adaptive.publicView a b vk := by
  simp [embedded,field,GenericThresholdSig.Adaptive.publicView,encodeTuple_append',encodeTuple_cons,List.append_assoc]

theorem bounds (T : ℕ) (pre post : Word) : (code T pre post).LoopFree ∧ (code T pre post).CoinFree ∧
    (code T pre post).pcount≤50*(T+1)+pre.length+post.length+30 := by
  have a := cf_rdN (5:Fin 42) 3 39 (T+1)
  have b := cf_rdN (6:Fin 42) 3 39 (T+1)
  have c := coinFree_putW (2:Fin 42) (true::pre)
  have d := cf_frmN (2:Fin 42) 6 T
  have e := NumberKit.coinFree_emitW (2:Fin 42) post
  have f := cf_clrs [3,5,6]
  constructor
  · simp [code,LoopFree,lf_rdN,lf_frmN,loopFree_putW,DHM.lf_emitW,lf_clrs]
  constructor
  · simp only [CoinFree] at *
    simp [code,coinFreeB,a,b,c,d,e,f]
  · simp [code,pcount,pcount_rdN,pcount_frmN,pcount_putW,DHM.pcount_emitW,pcount_clrs];omega

end Foundations.ThresholdCCASessionInit
