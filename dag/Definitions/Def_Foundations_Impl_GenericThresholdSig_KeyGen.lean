import Definitions.Def_Foundations_Impl_GenericThresholdSig_Packer
import Definitions.Def_Foundations_HashSign_SignMachine

/-! # Key-generation machine for both generic threshold constructions -/
namespace Foundations.GenericThresholdSig.KeyGenTape
open SigabaNeo Turing
open GenericThresholdDec.KeyLoop (readKey)
open GenericThresholdSig (iid)

theorem iid_snoc (μ : PMF Key) (n : ℕ) : iid μ (n+1) =
    (iid μ n).bind (fun ks => μ.map (fun k => ks ++ [k])) := by
  induction n with
  | zero => simp [iid,PMF.pure_map,← PMF.bind_pure_comp,Function.comp_def]
  | succ n ih =>
    change μ.bind (fun k => (iid μ (n+1)).map (k :: ·)) =
      (μ.bind (fun k => (iid μ n).map (k :: ·))).bind _
    rw [ih,PMF.bind_bind]
    congr 1
    funext k
    simp [PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]

theorem iid_reverse (μ : PMF Key) (n : ℕ) : (iid μ n).map List.reverse = iid μ n := by
  induction n with
  | zero => simp [iid,PMF.pure_map]
  | succ n ih =>
    conv_rhs => rw [iid_snoc]
    simp only [iid,PMF.map_bind,PMF.map_comp]
    rw [show (fun k => PMF.map (List.reverse ∘ fun x : List Key => k :: x) (iid μ n)) =
      (fun k => (iid μ n).map (fun ks => ks ++ [k])) from by
        funext k
        conv_rhs => rw [← ih,PMF.map_comp]
        simp [Function.comp_def]]
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    rfl

theorem seq_wire (μ : PMF Key) (n : ℕ) :
    Threshold.seqPMF (List.replicate n (μ.map NormalizeKey.wire)) =
      (iid μ n).map (List.map NormalizeKey.wire) := by
  induction n with
  | zero => simp [Threshold.seqPMF,iid,PMF.pure_map]
  | succ n ih =>
    rw [List.replicate_succ]
    change ((μ.map _).bind fun w => (Threshold.seqPMF _).map (w :: ·)) = _
    rw [ih,PMF.bind_map,iid,PMF.map_bind]
    congr 1
    funext k
    simp [Function.comp_def,PMF.map_comp]

def encoded (idx : Bool) (ks : List Key) :=
  encodeTuple [encodeTuple (ks.map Prod.fst),encodeTuple (ks.map Prod.fst),
    encodeTuple (PackTape.secrets idx 0 ks)]

noncomputable def canonical (M : Machine) := M.andThenLin (NormalizeKey.machine M.time)
noncomputable def machine (idx : Bool) (M : Machine) (x : Word) (n : ℕ) :=
  KeyLoop.batch (canonical M) (PackTape.packM idx (MultiTapeTM.frame x).length (n+M.time) n) x n

theorem length_read (w : Word) : (readKey w).1.length ≤ w.length ∧ (readKey w).2.length ≤ w.length := by
  constructor
  · exact ElGamalR.length_getD_decodeTuple 2 w
  · exact HashSignM.length_decode2_le w

theorem run_machine (idx : Bool) (M : Machine) (x input : Word) (n : ℕ) :
    (machine idx M x n).run input = (iid ((M.run x).map readKey) n).map (encoded idx) := by
  let μ := (M.run x).map readKey
  let Q := PackTape.packM idx (MultiTapeTM.frame x).length (n+M.time) n
  have hm : (canonical M).run x = μ.map NormalizeKey.wire := by
    rw [canonical,Machine.run_andThenLin]
    dsimp only [μ]
    rw [PMF.map_comp,← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro w hw
    exact NormalizeKey.run_machine _ _ (MLoop.length_le_time_of_mem_run M x w hw)
  rw [machine,KeyLoop.batch_run,hm,seq_wire,PMF.bind_map]
  change ((iid μ n).bind fun ks => Q.run _) = _
  have he : ((iid μ n).bind fun ks => Q.run (MultiTapeTM.frame x ++ encodeTuple (ks.map NormalizeKey.wire).reverse)) =
      (iid μ n).map (encoded idx ∘ List.reverse) := by
    rw [← PMF.bind_pure_comp]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro ks hk
    obtain ⟨hlen,hks⟩ := iid_support μ n ks hk
    have hrev : ks.reverse.length = n := by simpa using hlen
    have h := PackTape.run_packM idx (MultiTapeTM.frame x) (n+M.time) ks.reverse (by omega) (by
      intro k hk
      obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp (hks k (List.mem_reverse.mp hk))
      have h1 := length_read w
      have h2 := MLoop.length_le_time_of_mem_run M x w hw
      exact ⟨by omega,by omega⟩)
    simpa [Q,hrev,encoded] using h
  rw [he,← PMF.map_comp,iid_reverse]

end Foundations.GenericThresholdSig.KeyGenTape
