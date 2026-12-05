import Definitions.Def_Foundations_FSForkController
import CslibFrontier.Probability.IID

/-! # Native two-vector challenge sampler for the ROM signature fork
The tape draws both vectors by independent fair coins. Their exact distribution
is uniform over functions to fixed-width challenges, including zero width.
The first guest argument and the saved copy of the private state are identical. -/
namespace Foundations.FSForkStart
open SigabaNeo Cslib ROM SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM ElGamalM FSChallengeSplice
open Probability Probability.PMF
theorem uniformPack (r ℓ : ℕ) : (PMF.uniformOfFintype (Fin r → BitString ℓ)).map pack=uniformWord (r*ℓ) := by
  rw [←iid_uniformOfFintype]
  induction r with
  | zero => simp [iid,pack,uniformWord]
  | succ r ih =>
    rw [Nat.succ_mul,Nat.add_comm (r*ℓ) ℓ]
    rw [iid]
    simp only [monad_bind_eq_bind]
    rw [PMF.map_bind,show uniformWord (ℓ+r*ℓ)=_ from BitString.uniformList_add ℓ (r*ℓ)]
    unfold BitString.uniformList
    rw [PMF.bind_map]
    apply congrArg (PMF.bind _);funext c
    change _=(uniformWord (r*ℓ)).map (List.ofFn c++·)
    rw [←ih,PMF.map_comp,PMF.map_comp]
    apply congrArg (fun f => PMF.map f _);funext v
    simpa [Function.comp_def] using cons (Fin.cons c v)
def B (n w : ℕ) := 8*(n+w+1)
def code (n w : ℕ) : Prog 42 := mvL 2 38 w ⨾ .prim (.copy 3 38) ⨾ .prim (.copy 4 1) ⨾
    .prim (.copy 5 2) ⨾ frmL 6 (B n w) [4,5] ⨾ frmL 41 (B n w) [6,1,2,3]
theorem shape (n w : ℕ) : (code n w).LoopFree ∧ (code n w).CoinFree :=
  ⟨⟨lf_mvL ..,trivial,trivial,trivial,lf_frmL ..,lf_frmL ..⟩,
    EtMR.cf_seq2 (cf_mvL ..) (EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_frmL ..) (cf_frmL ..)))))⟩
noncomputable def machine (n w : ℕ) := parseCM [1] (w+w) (code n w) (B n w) (B n w)
def out (s a b : Word) := encodeTuple [encodeTuple [s,a],s,a,b]
theorem raw (n w : ℕ) (s : Word) (hs : s.length≤n) :
    (machine n w).run (encodeTuple [s])=(uniformWord w).bind (fun a => (uniformWord w).map (out s a)) := by
  rw [machine,run_parseCM _ (by unfold Reserved;decide) _ _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp [B];omega) (by simp [B,encodeTuple_cons,encodeTuple_nil];omega),
    BitString.uniformList_add w w,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support;intro a ha
  have la := BitString.length_of_mem_support_uniformList ha
  rw [PMF.map_comp]
  apply Probability.PMF.map_congr_on_support;intro b hb
  have lb := BitString.length_of_mem_support_uniformList hb
  simp only [Function.comp_apply,code,run_seq,run_prim,run_mvL (by decide : (2:Fin 42)≠38)]
  rw [run_frmL_full 6 (B n w) [4,5] _ (by decide) (by decide) (by
    simp [ld,updApp,Prim.apply,Function.update_apply,List.take_left' la,B];omega)]
  rw [run_frmL_full 41 (B n w) [6,1,2,3] _ (by decide) (by decide) (by
    simp [ld,updApp,clrL,Prim.apply,Function.update_apply,List.take_left' la,List.drop_left' la,B,encodeTuple_cons,encodeTuple_nil];omega)]
  simp [out,ld,updApp,clrL,Prim.apply,Function.update_apply,List.take_left' la,List.drop_left' la]
theorem law (n r ℓ : ℕ) (s : Word) (hs : s.length≤n) :
    (machine n (r*ℓ)).run (encodeTuple [s])=(PMF.uniformOfFintype (Fin r → BitString ℓ)).bind (fun a =>
      (PMF.uniformOfFintype (Fin r → BitString ℓ)).map (fun b => out s (pack a) (pack b))) := by
  rw [raw n _ s hs,←uniformPack r ℓ,PMF.bind_map]
  apply congrArg (PMF.bind _);funext a
  simp only [Function.comp_apply,PMF.map_comp];rfl
theorem cost (n w : ℕ) : (machine n w).cost≤KM*(1000*(n+w+1))^2 := by
  apply (cost_parseCM_le _ _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [code,pcount,pcount_mvL,pcount_frmL,B];omega
end Foundations.FSForkStart
