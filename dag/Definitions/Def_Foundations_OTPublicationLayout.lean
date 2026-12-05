import Definitions.Def_Foundations_OTPublicationBridge
import Definitions.Def_Foundations_OTPublicationOrder

/-! The block-table and independent-key presentations of the exposed encrypted
database have the same joint law, including all revealed keys. -/
namespace Foundations.OTPublication
open Cslib SigabaNeo AdaptiveOTSessions PRFOutputBlocks RevocationTree.SenderPrep
open scoped ENNReal

def flat {n : ℕ} (ks : Fin n → W) := (List.ofFn ks).flatten

theorem flat_slice {n : ℕ} (ks : Fin n → W) (w : ℕ) (hw : ∀ i,(ks i).length=w) (j : Fin n) :
    slice (flat ks) w j.val=ks j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    induction j using Fin.cases with
    | zero => simp [flat,List.ofFn_succ,slice,←hw 0]
    | succ i =>
      have h := ih (fun i => ks i.succ) (fun i => hw i.succ) i
      have hd : (ks 0).drop (i.val*w+w)=[] := List.drop_eq_nil_iff.mpr (by rw [hw];omega)
      simpa only [hd,flat,List.ofFn_succ,List.flatten_cons,slice,Fin.val_succ,Nat.succ_mul,
        List.drop_append,hw,Nat.add_sub_cancel_right,Nat.add_sub_cancel_left,
        List.drop_of_length_le (show (ks 0).length≤i.val*w+w by rw [hw];omega),List.nil_append] using h

theorem uniform_flat (n w : ℕ) :
    (draw n (fun _ => uniformWord w)).map flat = uniformWord (n*w) := by
  rw [←independent,PMF.map_comp]
  have h := congrArg (PMF.map PRF.funWord) (Probability.PMF.uniformOfFintype_map_equiv (flattenEquiv n w))
  rw [PMF.map_comp] at h
  refine Eq.trans ?_ h
  congr 1
  funext a
  exact (flatten_eq n w a).symm

def items {n : ℕ} (msg : Fin n → W) := List.ofFn fun i => (i.val,msg i)
def disclosed (n : ℕ) := List.ofFn fun i : Fin n => i.val+1

theorem encryptions_ofFn {n : ℕ} (p : Cipher.Params) (I : Impl AE.sig) (x : W)
    (idx : Fin n → ℕ) (ms : Fin n → W) :
    encryptions p I x (List.ofFn fun i => (idx i,ms i)) =
      (publish p I (fun i => slice x p.keyLen (idx i)) ms).map List.ofFn := by
  induction n with
  | zero => simp [publish,draw,encryptions,PMF.pure_map]
  | succ n ih =>
    rw [List.ofFn_succ,encryptions,ih]
    simp only [publish,draw,PMF.map_bind,PMF.map_comp,Function.comp_def]
    congr 1;funext c
    congr 1;funext cs
    simp [List.ofFn_succ]

theorem uniform_database {n : ℕ} (p : Cipher.Params) (I : Impl AE.sig) (m : W) (ms : Fin n → W) :
    distribution p I (items (Fin.cons m ms)) (disclosed n) (uniformWord ((n+1)*p.keyLen)) =
    (draw (n+1) (fun _ => uniformWord p.keyLen)).bind fun ks =>
      (publish p I ks (Fin.cons m ms)).map fun cs =>
        encodeTuple (List.ofFn (fun i : Fin n => ks i.succ) ++ List.ofFn cs) := by
  rw [distribution,←uniform_flat,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro ks hk
  have eq := flat_slice ks p.keyLen (fun i => BitString.length_of_mem_support_uniformList
    (draw_support _ _ ks hk i))
  simp only [items,encryptions_ofFn,Function.comp_def,eq,PMF.map_comp,keys,disclosed,List.map_ofFn]
  congr 1
  funext cs
  have e (i : Fin n) : slice (flat ks) p.keyLen (i.val+1)=ks i.succ := eq i.succ
  simp [Function.comp_def,e]

end Foundations.OTPublication
