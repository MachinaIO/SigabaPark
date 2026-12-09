import Definitions.Def_Foundations_ThresholdCCAResume
import Definitions.Def_Foundations_ThresholdBatchTransaction

/-! # Authenticating the ordinary opening and inserting it among the auxiliary replies -/
namespace Foundations.ThresholdCCAOpenResume
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing GGMHM GenericThresholdDec
open GenericThresholdSig (Word)

noncomputable def machine (B j : ℕ) :=
  ((ThresholdCCAPackets.machine B .replace).andThenLin
    (ThresholdCCAResume.carry (Wires.decoded (Authenticate.machine B)) B)).andThenLin
      (ThresholdBatchTransaction.finish B j)

theorem untag_length (d a : Word) : (untag d a).length≤a.length := by
  cases a with
  | nil => simp [untag]
  | cons tag x =>
    cases tag with
    | false => simp [untag]
    | true =>
      rw [Authenticate.untag_true]
      split
      · next h =>
        have w := congrArg List.length h
        simp [GGM.length_encodeTuple'] at w
        simp only [List.length_cons];omega
      · simp

theorem law (B : ℕ) (l r : List Word) (a d st : Word) (ha : a.length≤B) (hd : d.length≤B)
    (hs : st.length≤B) (hv : (encodeTuple (l++r)).length≤B) (hl : ∀ x∈l,x.length≤B) :
    (machine B l.length).run (encodeTuple [a,d,encodeTuple (l++r),st]) =
      PMF.pure (encodeTuple [encodeTuple (l++untag d a::r),st]) := by
  have form := ThresholdCCAPackets.law B .replace a d (encodeTuple (l++r)) st [] [] ha hd hv hs (by simp) (by simp)
  simp only [ThresholdCCAPackets.input,ThresholdCCAPackets.output] at form
  have auth := ThresholdCCAResume.carry_run (Wires.decoded (Authenticate.machine B)) B
    (encodeTuple [a,d]) [encodeTuple (l++r),st] (by
      simp only [ThresholdCCAResume.cap,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame]
      omega)
  rw [Wires.decoded_run,Authenticate.run_machine _ _ _ hd ha,PMF.pure_map,PMF.pure_map] at auth
  have dec : StreamCipher.dec1 (encodeTuple [untag d a])=untag d a := by
    unfold StreamCipher.dec1
    rw [show 1=[untag d a].length from rfl,decodeTuple_encodeTuple];rfl
  rw [dec] at auth
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,form,PMF.pure_bind,auth,PMF.pure_bind]
  exact ThresholdBatchTransaction.finish_run B l r _ st ((untag_length ..).trans ha) hs hv hl

open MerkleBounds in
theorem cost {ι : Type} {z B j : ι → ℕ} (hb : Poly z B) (hj : Poly z j) :
    Poly z (fun i => (machine (B i) (j i)).cost) := by
  have prep := ((const KM).mul (((const 100000).mul (hb.add (const 1))).pow 2)).of_le
    (fun i => ThresholdCCAPackets.cost (B i) .replace)
  have auth := ((const KM).mul (((const 300).mul (hb.add (const 1))).pow 2)).of_le
    (fun i => MachineBounds.auth_cost (B i))
  exact GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost prep
    (UniformCost.carry (UniformCost.decoded auth) ((const 100).mul (hb.add (const 1)))))
    (ThresholdBatchTransaction.finish_cost hb hj)

end Foundations.ThresholdCCAOpenResume
