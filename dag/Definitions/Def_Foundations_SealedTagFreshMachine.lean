import Definitions.Def_Foundations_OneAssociatedCandidate
import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_EtM_OneTime

/-! Theorem 9.3, fresh-IV branch. Generate independent uniform candidate
message and tag bits on two tapes, then output their canonical frame. On the
MAC channel the sole administrative request is outside the message domain. -/
namespace Foundations.SealedTagFreshMachine
open SigabaNeo Tape Tape.Prog GlueP ElGamalM GGMHM Cslib
abbrev W := List Bool
def program (m t : ℕ) : Prog 42 :=
  DHM.coinsP 2 11 m ⨾ DHM.coinsP 3 11 t ⨾ frmL 41 (m+t) [2,3]
theorem shape (m t : ℕ) : (program m t).LoopFree :=
  ⟨DHM.lf_coinsP ..,DHM.lf_coinsP ..,lf_frmL ..⟩
noncomputable def core (m t : ℕ) := boundedM (program m t) 0

noncomputable def distribution (m t : ℕ) :=
  (uniformWord m).bind fun x => (uniformWord t).map fun y => encodeTuple [x,y]

theorem core_run (m t : ℕ) (input : W) : (core m t).run input = distribution m t := by
  rw [core,boundedM,XProg.run_toMachineB (.prog (program m t)) (wf_of_lf _ (shape m t))]
  change ((program m t).law (inputStore 0 (input.take 1))).map _ = _
  simp only [program,distribution,law_seq,DHM.law_coinsP (by decide : (2:Fin 42) ≠ 11) m (inputStore 0 (input.take 1)) (by rfl),
    PMF.map_bind,PMF.bind_map,Function.comp_def]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  have hl := BitString.length_of_mem_support_uniformList hx
  simp only [inputStore,Function.update_of_ne (by decide : (2:Fin 42)≠0),List.nil_append]
  rw [DHM.law_coinsP (by decide : (3:Fin 42) ≠ 11) t _ (by simp [Function.update_apply])]
  simp only [
    PMF.map_bind,PMF.bind_map,Function.comp_def]
  rw [← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  have hl' := BitString.length_of_mem_support_uniformList hy
  rw [law_eq_run_of_coinFree _ (cf_frmL ..),PMF.pure_map]
  rw [run_frmL_full 41 (m+t) [2,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [inputStore,hl,hl'])]
  simp [clrL,updApp,inputStore]

def width (p : MAC.Params) := p.msgLens.sup id+1
def request (p : MAC.Params) := List.replicate (width p) false
theorem invalid (p : MAC.Params) : ¬MAC.IsMsg p (request p) := by
  intro h
  have hm : width p ∈ p.msgLens := by simpa [MAC.IsMsg,HasLen,request] using h
  have hi : width p ≤ p.msgLens.sup id := Finset.le_sup (f:=id) hm
  unfold width at hi
  omega

noncomputable def forger (p : MAC.Params) (m t : ℕ) := QFetchU.machine (request p) 0 (core m t)
theorem experiment (p : MAC.Params) (I : Impl MAC.sig) (m t : ℕ) :
    EtM.OneTime.forge p I (forger p m t) =
      (uniformWord p.keyLen).bind fun k => (distribution m t).bind (MAC.forgeryWins p I k []) := by
  unfold EtM.OneTime.forge forger
  apply congrArg (PMF.bind _)
  funext k
  have he : MAC.signOracle p I k (Fin.last 0,request p) [] = PMF.pure ([],[]) := by
    simp [MAC.signOracle,invalid]
  rw [QFetchU.machine_law _ _ _ _ _ (by
    rw [he]
    intro z hz
    obtain rfl : z=([],[]) := by simpa using hz
    exact le_rfl),he,PMF.pure_bind,LamportR.runWith_closed,core_run,PMF.bind_map]
  rfl

def budget (p : MAC.Params) (m t : ℕ) :=
  QFetchU.factor 0 (width p) 0 * (KM+6*3^42*65*241) * (32*(m+t+1))^2

theorem cost (p : MAC.Params) (m t : ℕ) : (forger p m t).cost ≤ budget p m t := by
  have hc := cost_boundedM_le _ (shape m t) 0
  have hp : 0+pcount (program m t)+2 ≤ 32*(m+t+1) := by
    simp [program,pcount,DHM.pcount_coinsP,pcount_frmL]; omega
  have h := (QFetchU.machine_cost (request p) 0 (core m t)).trans (Nat.mul_le_mul_left _
    (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2))))
  simpa only [forger,request,List.length_replicate,budget,Nat.mul_assoc] using h

end Foundations.SealedTagFreshMachine
