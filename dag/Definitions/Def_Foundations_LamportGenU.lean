import Definitions.Def_Foundations_LamportEntryU

/-! # Uniform Lamport key generation by one shared public-key traversal -/
namespace Foundations.LamportGenU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM
open Foundations.LamportEntryU

def width (n q : ℕ) := q*(2*n+1)
def preserveKeys (pw : List Bool) (n q : ℕ) : Prog 42 :=
  .prim (.copy 2 41) ⨾ .prim (.copy 3 41) ⨾ .prim (.clear 41) ⨾ entry pw n (cap pw n q (width n q))

def sampleP (pw : List Bool) (n q : ℕ) := LamportKeysU.keys n q ⨾ preserveKeys pw n q

theorem lf_init (pw : List Bool) (n q : ℕ) : (preserveKeys pw n q).LoopFree := ⟨trivial,trivial,trivial,lf ..⟩
theorem cf_init (pw : List Bool) (n q : ℕ) : (preserveKeys pw n q).CoinFree := by
  simpa [preserveKeys,CoinFree,coinFreeB] using cf pw n (cap pw n q (width n q))

noncomputable def sampleM (pw : List Bool) (n q L : ℕ) := pM (sampleP pw n q) L

theorem sample_run (pw x : List Bool) (n q L : ℕ) (h : x.length≤L) :
    (sampleM pw n q L).run x = (uniformWords n q).map fun xs =>
      LamportMap.state pw (encodeTuple xs) xs [] := by
  rw [sampleM,run_pM_law _ (show (sampleP pw n q).LoopFree from ⟨LamportKeysU.lf ..,lf_init ..⟩) _ _ h,
    sampleP,law_seq,LamportKeysU.law_keys _ _ _ (by rfl) (by rfl),PMF.map_bind,PMF.bind_map,
    ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hl,hw⟩ := mem_support_uniformWords hxs
  simp only [Function.comp_apply]
  rw [law_eq_run_of_coinFree _ (cf_init pw n q),PMF.pure_map]
  simp only [preserveKeys,run_seq,
    run_prim,Prim.apply]
  apply congrArg PMF.pure
  apply entry_run pw _ _ n q (width n q) _ _ hl hw <;> try rfl
  simpa [width,hl] using Glue.length_encodeTuple_eq xs n hw

def outCap (n q : ℕ) := 4*width n q+3
noncomputable def swapM (b : ℕ) := parseM [2,1] (frmL 41 b [1,2]) b b

theorem swap_run (a b : List Bool) (N : ℕ) (h : (encodeTuple [a,b]).length<N) :
    (swapM N).run (encodeTuple [a,b]) = PMF.pure (encodeTuple [b,a]) := by
  rw [swapM,run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (fun z hz => (LamportTapeHandler.component_le _ _ hz).trans_lt h) h.le]
  rw [PRFMAC.length_two] at h
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> simp [ld,updApp] <;> omega)]
  simp [ld,updApp]

noncomputable def machine (p : Params) (k : ℕ) (G : Machine) :=
  let pw := owPw p k
  let n := p.len
  let q := 2*p.msgLen
  (sampleM pw n q (2*(sigPw p).length+1)).andThenLin
    ((mapper G pw n q (width n q)).andThenLin (swapM (outCap n q)))

theorem machine_run (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (hfl : ∀ x : List Bool,x.length=p.len → (f x).length=p.len) :
    (machine p k (g.machine IterOneWay.Alg.eval)).run (encodeTuple [sigPw p]) =
      (uniformWords p.len (2*p.msgLen)).map fun xs => encodeTuple [encodeTuple (xs.map f),encodeTuple xs] := by
  rw [machine,Machine.run_andThenLin,sample_run _ _ _ _ _ (by simp [encodeTuple_single]),PMF.bind_map,
    ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro xs hxs
  obtain ⟨hl,hw⟩ := mem_support_uniformWords hxs
  have lx := Glue.length_encodeTuple_eq xs p.len hw
  have ly := Glue.length_encodeTuple_eq (xs.map f) p.len (by
    intro z hz; obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz;exact hfl u (hw u hu))
  simp only [Function.comp_apply,Machine.run_andThenLin]
  rw [mapper_run p k g f hf hfl _ _ _ _ (by simpa [width,hl] using lx) hl hw,PMF.pure_bind,
    swap_run _ _ _ (by simp [PRFMAC.length_two,outCap,width,lx,ly,hl];omega)]

def sampleCost (pw : List Bool) (n q L : ℕ) :=
  let b := cap pw n q (width n q)
  KM*(L+(q*(8*n+3)+1)+3+(8*(n+1)+4)+(pw.length+1)+(2*(5*b+2)+1)+(4*(5*b+2)+1)+1)^2

def swapCost (b : ℕ) := KM*(b+2*(8*b+2)+(2*(5*b+2)+1)+2)^2

theorem sample_cost (pw : List Bool) (n q L : ℕ) : (sampleM pw n q L).cost ≤ sampleCost pw n q L := by
  apply (cost_pM_le _ (show (sampleP pw n q).LoopFree from ⟨LamportKeysU.lf ..,lf_init ..⟩) L).trans (le_of_eq ?_)
  simp only [sampleP,preserveKeys,sampleCost,pcount,LamportKeysU.count,count]
  ring

theorem swap_cost (b : ℕ) : (swapM b).cost ≤ swapCost b := by
  simpa [swapM,swapCost,pcount_frmL] using cost_parseM_le [2,1] (lf_frmL 41 b [1,2]) b b

end Foundations.LamportGenU
