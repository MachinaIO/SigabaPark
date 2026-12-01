import Definitions.Def_Foundations_NoncePadPairDriver
import Definitions.Def_Foundations_GuardedPacketFrames

/-! Native request and reply programs for checking a runtime nonce, message and candidate tag against a tag backend. -/
namespace Foundations.NoncePadTestPacket
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib GlueP GGMHM ElGamalM
open NonceWordFilter (W)
def before (C : ℕ) : Prog 42 := .prim (.copy 41 3) ⨾ appendP 41 1 C
def after (C : ℕ) : Prog 42 := rdN 3 2 39 (C+1) ⨾ rdN 4 2 39 (C+1) ⨾ .prim (.eq 1 4 41)
noncomputable def request (C : ℕ) := parseM [1,2,3] (before C) (C+1) (6*C+4)
noncomputable def compare (C : ℕ) := parseM [1,2] (after C) (6*C+5) (16*C+12)
theorem request_law (C : ℕ) (m t v : W) (hm : m.length≤C) (ht : t.length≤C) (hv : v.length≤C) :
    (request C).run (encodeTuple [m,t,v])=PMF.pure (v++m) := by
  rw [request,run_parseM _ (by unfold Reserved;decide) _ (show (before C).LoopFree from ⟨trivial,loopFree_appendP ..⟩)
    (EtMR.cf_seq2 (by rfl) (coinFree_appendP ..)) _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)]
  simp [before,run_seq,run_prim,Prim.apply,run_appendP (by decide : (41:Fin 42)≠1),ld,updApp,List.take_of_length_le hm]
theorem compare_law (C : ℕ) (a m t v : W) (ha : a.length≤C) (hm : m.length≤C) (ht : t.length≤C) (hv : v.length≤C) :
    (compare C).run (encodeTuple [a,encodeTuple [m,t,v]])=PMF.pure [decide (a=t)] := by
  have size : (encodeTuple [m,t,v]).length≤6*C+3 := by simp [GGM.length_encodeTuple'];omega
  rw [compare,run_parseM _ (by unfold Reserved;decide) _ (show (after C).LoopFree from ⟨lf_rdN ..,lf_rdN ..,trivial⟩)
    (EtMR.cf_seq2 (cf_rdN ..) (EtMR.cf_seq2 (cf_rdN ..) (by rfl))) _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl <;> omega) (by simp [PRFMAC.length_two];omega)]
  simp only [after,run_seq]
  rw [run_rdN (by decide : (3:Fin 42)≠2) (by decide : (3:Fin 42)≠39) (by decide : (2:Fin 42)≠39)
    m (encodeTuple [t,v]) _ _ (by simp [ld,updApp,encodeTuple_cons]) (by simp [ld,updApp]) (by omega)]
  rw [run_rdN (by decide : (4:Fin 42)≠2) (by decide : (4:Fin 42)≠39) (by decide : (2:Fin 42)≠39)
    t (encodeTuple [v]) _ _ (by simp [encodeTuple_cons]) (by simp [ld,updApp]) (by omega)]
  simp [run_prim,Prim.apply,ld,updApp]
end Foundations.NoncePadTestPacket
