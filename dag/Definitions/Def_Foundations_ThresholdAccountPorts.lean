import Definitions.Def_Foundations_ThresholdSignatureGate
import Definitions.Def_Foundations_ThresholdSessionInit
import Definitions.Def_Foundations_ThresholdAccountEmbedding

/-! Native input-view and final forgery channels for Game 22.3. The initial
state contains the dynamically installed public key vector. Every other secret
key is fixed auxiliary data. -/
namespace Foundations.ThresholdAccountPorts
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM GlueP ElGamalM GGMHM
open ThresholdSetupPacket (table)
abbrev W := List Bool
def fetch (pre post : W) (B : ℕ) : Prog 42 :=
  putW 1 pre ⨾ .prim (.copy 3 2) ⨾ .prim (.tail 3) ⨾ .prim (.copy 4 3) ⨾
    frmL 1 B [3,4] ⨾ NumberKit.emitW 1 post

def view (pre post st : W) := pre++encodeTuple [st.tail,st.tail]++post

theorem fetch_run (pre post : W) (B : ℕ) (q st : W) (hs : st.length≤B) :
    (fetch pre post B).run (table q [] st)=table q (view pre post st) st := by
  simp only [fetch,run_seq,run_putW,run_prim,Prim.apply,NumberKit.run_emitW]
  rw [run_frmL_full 1 B [3,4] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [table,Inline.layout] <;> omega)]
  funext i
  fin_cases i <;> simp [table,Inline.layout,clrL,view]

theorem fetch_shape (pre post : W) (B : ℕ) : (fetch pre post B).LoopFree ∧ (fetch pre post B).CoinFree ∧
    (fetch pre post B).pcount≤pre.length+post.length+100*(B+1) := by
  have hp := coinFree_putW (1:Fin 42) pre
  have hf := cf_frmL (1:Fin 42) B [3,4]
  have hs := NumberKit.coinFree_emitW (1:Fin 42) post
  refine ⟨⟨loopFree_putW ..,trivial,trivial,trivial,lf_frmL ..,DHM.lf_emitW ..⟩,?_,?_⟩
  · simp only [CoinFree] at *;simp [fetch,coinFreeB, *]
  · simp [fetch,pcount,pcount_putW,pcount_frmL,DHM.pcount_emitW];omega

def clipped (N n t B j L : ℕ) : Prog 42 :=
  ThresholdSignatureGate.program N n t B j ⨾ .prim (.copy 4 1) ⨾ .prim (.clear 1) ⨾ mvL 1 4 L ⨾ .prim (.clear 4)

theorem clipped_run (p : ThresholdSig.Params) (N B j L : ℕ) (q st : W) (hq : q.length≤N) :
    (clipped N p.n p.t B j L).run (table q [] st) =
      table q ((GenericThresholdSig.Adaptive.submission p B j q).take L) st := by
  simp only [clipped,run_seq,ThresholdSignatureGate.program_run p N B j q st hq,run_prim,Prim.apply,run_mvL (by decide : (1:Fin 42)≠4)]
  funext i;fin_cases i <;> simp [table,Inline.layout]

theorem clipped_shape (N n t B j L : ℕ) : (clipped N n t B j L).LoopFree ∧
    (clipped N n t B j L).CoinFree ∧ (clipped N n t B j L).pcount≤ThresholdSignatureGate.count N n t B j+4*L+9 := by
  obtain ⟨hf,hc,hn⟩ := ThresholdSignatureGate.bounds N n t B j
  refine ⟨⟨hf,trivial,trivial,lf_mvL ..,trivial⟩,?_,?_⟩
  · have hm := cf_mvL (1:Fin 42) 4 L
    simp only [CoinFree] at *;simp [clipped,coinFreeB, *]
  · simp [clipped,pcount,pcount_mvL];omega

end Foundations.ThresholdAccountPorts
