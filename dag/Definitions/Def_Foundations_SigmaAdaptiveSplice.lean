import Definitions.Def_Foundations_SigmaBookReplay

/-! Fixed-width queue jobs store the two variable-length prefixes as framed fields.
The unused capacity is a third field. The same compiled trial works for every
stopping position and samples independent suffixes after the two prefixes. -/
set_option maxHeartbeats 1000000
namespace Foundations.SigmaAdaptiveSplice
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GlueP GGMHM ElGamalM
open GQTape ShamirRoot RSAHashWires RSAHashStages
abbrev W := List Bool
def job (g n : ℕ) (b p : W) := encodeTuple [b,p,List.replicate (g+n-(b.length+p.length)) false]
def width (g n : ℕ) := 2*(g+n)+3
theorem job_width (g n : ℕ) (b p : W) (hc : b.length≤g) (hv : p.length≤n) : (job g n b p).length=width g n := by
  simp [job,width,encodeTuple_cons,encodeTuple_nil];omega
def code (g n : ℕ) : Prog 42 :=
  .prim (.copy 5 1) ⨾ dropL 5 g ⨾ mvL 2 1 g ⨾ mvL 3 5 n ⨾ mvL 6 2 g ⨾ mvL 7 3 n ⨾ frmL 41 (g+n) [6,7]
theorem shape (g n : ℕ) : (code g n).LoopFree ∧ (code g n).CoinFree := by
  refine ⟨⟨trivial,lf_dropL ..,lf_mvL ..,lf_mvL ..,lf_mvL ..,lf_mvL ..,lf_frmL ..⟩,?_⟩
  simp only [code,CoinFree,coinFreeB,Bool.true_and,Bool.and_eq_true]
  exact ⟨cf_dropL ..,cf_mvL ..,cf_mvL ..,cf_mvL ..,cf_mvL ..,cf_frmL ..⟩
noncomputable def splice (g n : ℕ) := parseM [1,2,3,4] (code g n) (g+n+1) (4*(g+n)+4)
def tapes (g n : ℕ) (b p c v : W) := encodeTuple [(b++c).take g,(p++v).take n]
theorem splice_run (g n : ℕ) (b p c v : W) (hc : b.length≤g) (hp : p.length≤n)
    (cg : c.length=g) (vn : v.length=n) :
    (splice g n).run (Turing.MultiTapeTM.frame (c++v)++job g n b p)=PMF.pure (tapes g n b p c v) := by
  let pad := List.replicate (g+n-(b.length+p.length)) false
  change (splice g n).run (encodeTuple [c++v,b,p,pad])=_
  rw [splice,run_parseM _ (by unfold Reserved;decide) _ (shape g n).1 (shape g n).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl|rfl|rfl <;> simp [pad, *] <;> omega)
    (by simp [pad,encodeTuple_cons,encodeTuple_nil,cg,vn];omega)]
  simp only [code,run_seq,run_prim,Prim.apply,run_dropL,run_mvL (by decide : (2:Fin 42)≠1),
    run_mvL (by decide : (3:Fin 42)≠5),run_mvL (by decide : (6:Fin 42)≠2),run_mvL (by decide : (7:Fin 42)≠3)]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp] <;> omega)]
  simp [tapes,ld,updApp,←cg,←vn]
noncomputable def unwrap (g n : ℕ) := route [g+n,width g n] (.cat (.framed (.reg 0)) (.reg 1))
noncomputable def machine (g n : ℕ) := (SigmaReplayClosedSplice.draw (g+n) (width g n)).M.andThenLin
  ((unwrap g n).M.andThenLin (splice g n))
theorem execution (g n : ℕ) (b p : W) (hb : b.length≤g) (hp : p.length≤n) :
    (machine g n).run (job g n b p)=(uniformWord g).bind fun c => (uniformWord n).map (tapes g n b p c) := by
  have len := job_width g n b p hb hp
  rw [machine,Machine.run_andThenLin,SigmaReplayClosedSplice.draw_run _ _ _ len,PMF.bind_map,
    show uniformWord (g+n)=_ from BitString.uniformList_add g n,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro c hc
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  have cl := BitString.length_of_mem_support_uniformList hc
  have vl := BitString.length_of_mem_support_uniformList hv
  have routeLaw := route_run [g+n,width g n] (.cat (.framed (.reg 0)) (.reg 1)) [c++v,job g n b p] (by simp [cl,vl,len])
  have un : (unwrap g n).M.run (encodeTuple [c++v,job g n b p])=PMF.pure (Turing.MultiTapeTM.frame (c++v)++job g n b p) := by
    simpa [unwrap,eval,frame_id] using routeLaw
  exact (followed (unwrap g n) (SigmaParallel.stage (splice g n)) _ _ un).trans (splice_run g n b p c v hb hp cl vl)
end Foundations.SigmaAdaptiveSplice
