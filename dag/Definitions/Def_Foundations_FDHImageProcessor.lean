import Definitions.Def_Foundations_HashAuthMachine
import Definitions.Def_Foundations_ROMKDFSlotTape
import Definitions.Def_Foundations_FDHTDFComponents
import Definitions.Def_Foundations_ThresholdGSFlatRelayCost

/-! # Native public-image postprocessor for full-domain hash
The hash relay receives a sampled preimage and the original adversarial
query. It frames a call to the public TDP evaluator, decodes its output,
and suppresses the response for oversized queries. The original query is
carried through the evaluator on tapes. -/
namespace Foundations.FDHImageProcessor
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open GlueP GGMHM ElGamalM ROM

def prep (pw pk : Word) (B : ℕ) : Prog 42 :=
  putW 3 pw ⨾ putW 4 pk ⨾ frmL 5 B [3,4,1] ⨾ frmL 41 (6*B+3) [5,2]
def finish (limit : ℕ) : Prog 42 := dropL 2 limit ⨾ .ifBlank 2 (.prim (.copy 41 1)) (.prim (.clear 41))
theorem prepFlags (pw pk : Word) (B : ℕ) : (prep pw pk B).LoopFree ∧ (prep pw pk B).CoinFree :=
  ⟨⟨loopFree_putW ..,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,
    Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩
theorem endFlags (limit : ℕ) : (finish limit).LoopFree ∧ (finish limit).CoinFree :=
  ⟨⟨lf_dropL ..,trivial,trivial⟩,Bool.and_eq_true_iff.mpr ⟨cf_dropL ..,rfl⟩⟩
noncomputable def parser (P : Prog 42) (B : ℕ) := parseM [1,2] P (B+1) (4*B+2)
noncomputable def processor (M : Machine) (pw pk : Word) (B limit : ℕ) :=
  Carry.carry (parser (prep pw pk B) B) (HashAuthMachine.decoded M)
    (parser (finish limit) (B+M.time)) (24*B+12)

theorem parse (P : Prog 42) (flags : P.LoopFree ∧ P.CoinFree) (B : ℕ) (u v : Word)
    (hu : u.length≤B) (hv : v.length≤B) :
    (parser P B).run (encodeTuple [u,v]) = PMF.pure (P.run (ld [1,2] [u,v]) 41) :=
  run_parseM _ (by unfold Reserved;decide) _ flags.1 flags.2 _ _ _ rfl
    (by intro z hz; simp at hz;rcases hz with rfl|rfl <;> omega) (by simp [GGM.length_encodeTuple'];omega)

theorem prepare (pw pk u v : Word) (B : ℕ) (hp : pw.length≤B) (hk : pk.length≤B)
    (hu : u.length≤B) (hv : v.length≤B) :
    (parser (prep pw pk B) B).run (encodeTuple [u,v]) =
      PMF.pure (encodeTuple [encodeTuple [pw,pk,u],v]) := by
  rw [parse _ (prepFlags ..) _ _ _ hu hv]
  simp only [prep,run_seq,run_putW]
  rw [run_frmL_full 5 B [3,4,1] _ (by decide) (by decide) (by
    intro i hi; simp at hi;rcases hi with rfl|rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rw [run_frmL 41 _ [5,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL]
theorem finalize (B limit : ℕ) (u v : Word) (hu : u.length≤B) (hv : v.length≤B) :
    (parser (finish limit) B).run (encodeTuple [u,v]) =
      PMF.pure (if v.length≤limit then u else []) := by
  rw [parse _ (endFlags ..) _ _ _ hu hv]
  simp [finish,run_seq,run_dropL,run_ifBlank,List.drop_eq_nil_iff,ld,updApp,run_prim,Prim.apply]
  split <;> rfl

theorem law (M : Machine) (pw pk u v : Word) (B limit : ℕ) (hp : pw.length≤B) (hk : pk.length≤B)
    (hu : u.length≤B) (hv : v.length≤B) :
    (processor M pw pk B limit).run (encodeTuple [u,v]) =
      (M.run (encodeTuple [pw,pk,u])).map (fun y => if v.length≤limit then StreamCipher.dec1 y else []) := by
  rw [processor,Carry.run_carry_tuple _ _ _ _ _ _ [v] (prepare pw pk u v B hp hk hu hv)
    (by simp [GGM.length_encodeTuple'];omega),HashAuthMachine.run_decoded,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  exact finalize _ _ _ _ ((ElGamalM.length_dec1_le y).trans
    ((MLoop.length_le_time_of_mem_run _ _ _ hy).trans (by omega))) (by omega)

end Foundations.FDHImageProcessor
