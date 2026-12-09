import Definitions.Def_Foundations_PKE_HybridEncRoutine

/-! # The four forwarding programs and their clocks on a common tape layout -/

set_option maxHeartbeats 1200000

namespace Foundations.PKE.HybridRelay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing Cslib MRoutine ElGamalM EtMR

noncomputable def family (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ) :
    Fin 4 → Relay.FwdRoutine (nT (localEnc impl)) 2 :=
  let M := localEnc impl
  let W := fieldCap p impl A j
  ![encRoutine M p W A.time (cost impl + 1),
    decRoutine M W A.time (cost impl + 1) (6 * W + cost impl + 4),
    idle (42 + mTapes M), initRoutine M j (viewCap p impl - 1) (6 * W + 3)]

noncomputable def routines (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ) :
    Routines p impl A j where
  scratch := 42 + mTapes (localEnc impl)
  H := family p impl A j
  Q := ∑ o, (family p impl A j o).time
  clock o := Finset.single_le_sum (f := fun o => (family p impl A j o).time)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ o)
  realizes pk sk b o w s hw hs := by
    fin_cases o
    · exact encRoutine_joint p impl A j pk sk b w s hw hs
    · exact decRoutine_joint p impl A (localEnc impl) j pk sk b w s hw hs
    · exact idle_realizes p impl j A.time _ _ w s
    · exact initRoutine_joint p impl A (localEnc impl) j pk sk b w s hs

theorem enc_states (M : Machine) (p : Params) (W n lim : ℕ) :
    Fintype.card (encRoutine M p W n lim).State =
      2 * W + 25 + (encPrep p W n lim).size + (postReply W 37).size + (postReply W 41).size + machStates M := by
  unfold encRoutine
  rw [states_fwdF, Nat.card_sum,Nat.card_sum,natCard_takePhase,natCard_prog,natCard_option',
    Nat.card_sum,Nat.card_sum,natCard_queryPhase,natCard_prog,natCard_option',Nat.card_sum,
    Nat.card_sum,natCard_machPhase,natCard_prog,show Nat.card Unit = 1 by simp]
  omega

theorem dec_states (M : Machine) (W n lim B : ℕ) :
    Fintype.card (decRoutine M W n lim B).State =
      2 * W + 24 + (decPrep W n lim).size + (SchnorrIDR.fC false).size := by
  unfold decRoutine
  rw [states_fwdF,Nat.card_sum,Nat.card_sum,natCard_takePhase,natCard_prog,natCard_option',
    Nat.card_sum,Nat.card_sum,natCard_queryPhase,natCard_prog,show Nat.card Unit = 1 by simp]
  omega

theorem dec_count (W n lim : ℕ) : pcount (decPrep W n lim) ≤ n*(8*W+9)+21*W+lim+60 := by
  have := pcount_keepP [2,29,36]
  simp only [decPrep,pcount,admission_count,pcount_frmN,DHM.pcount_emitW,List.length_replicate,Prog.nop]
  omega

theorem post_count (W : ℕ) (i : Fin 42) : pcount (postReply W i) ≤ 44*W+106 := by
  have := saveReply_count W
  simp only [postReply,pcount]; omega

theorem family_resources (p : Params) (impl : Impl sig) (A : Machine 2) (j : ℕ) :
    let M := localEnc impl
    let W := fieldCap p impl A j
    let lim := cost impl + 1
    let n := A.time
    let L := viewCap p impl - 1
    resources (routines p impl A j) ≤
      (2*W+25 + (encPrep p W n lim).size + (postReply W 37).size + (postReply W 41).size + machStates M) +
      (2*W+24 + (decPrep W n lim).size + (SchnorrIDR.fC false).size) + 1 +
      (2*L+10+60*(31*(L+2)+2*j+70)) + encTime M p W n lim + decLimit W n lim (6*W+cost impl+4) +
      1 + (initRoutine M j L (6*W+3)).time + 3^(42+mTapes M) +
      (stateWord j ([],[])).length + cost impl + 1 := by
  dsimp only
  unfold resources routines
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Nat.add_zero]
  let M := localEnc impl
  let W := fieldCap p impl A j
  let lim := cost impl + 1
  let L := viewCap p impl - 1
  let I := initRoutine M j L (6*W+3)
  have hi : Fintype.card (idle (42 + mTapes M)).State = 1 := by
    unfold idle; rw [states_fwdF]; exact (show Nat.card Unit = 1 by simp)
  change Fintype.card (encRoutine M p W A.time lim).State + (Fintype.card (decRoutine M W A.time lim _).State +
    (Fintype.card (idle (42 + mTapes M)).State + Fintype.card I.State)) + (encTime M p W A.time lim +
    (decLimit W A.time lim (6*W+cost impl+4) + (1 + I.time))) + _ + _ + _ + _ ≤ _
  rw [enc_states,dec_states,hi]
  have h := initRoutine_states M j L (6*W+3)
  dsimp only [I,M,W,lim,L] at *
  omega

end Foundations.PKE.HybridRelay
