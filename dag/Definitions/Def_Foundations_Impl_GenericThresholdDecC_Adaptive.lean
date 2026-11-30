import Definitions.Def_Foundations_Impl_GenericThresholdDecC_GuardedLaws
import Definitions.Def_Foundations_Impl_GenericThresholdDecC_Hybrid
import Definitions.Def_Foundations_InlineRelay

/-! # Adaptive encryption hybrids in the guarded threshold CCA experiment

Each hop keeps the original setup and AD-only decryption handlers, including
the challenge-history restriction and all malformed decryption requests.
The endpoint games coincide for every adaptive three-oracle machine.
-/
namespace Foundations.GenericThresholdDecC.Hybrid
open SigabaNeo
open GenericThresholdSig (Word)
abbrev St := ThresholdDec.GameState × Finset ℕ
open Classical in
noncomputable def record (p : ThresholdDec.Params) (q : Fin 3 × Word) (s : St) :=
  if q.1=ThresholdDec.setupOp ∧ s.1.keys=none then
    match Threshold.decodeSet q.2 with
    | some L => if Threshold.IsIndexSet p.n (p.t-1) L then L else s.2
    | none => s.2
  else s.2
noncomputable def real (p : ThresholdDec.Params) (I : Impl ThresholdDec.sig) (bit : Bool)
    (q : Fin 3 × Word) (s : St) : PMF (Word × St) :=
  (ThresholdDec.ccaOracle p I false bit q s.1).map (fun r => (r.1,r.2,record p q s))

open Classical in
noncomputable def oracle (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k r : ℕ) (bit : Bool) (q : Fin 3 × Word) (s : St) : PMF (Word × St) :=
  if r=0 then real p (implementation p b S E) bit q s
  else if q.1=ThresholdDec.encOp then
    match s.1.keys,decodeArgs 3 q.2 with
    | some keys,some [m₀,m₁,d] =>
      if ThresholdDec.IsMsg p m₀ ∧ ThresholdDec.IsMsg p m₁ ∧ m₀.length=m₁.length ∧ ThresholdDec.IsAD p d ∧
          Threshold.IsIndexSet p.n (p.t-1) s.2 then
        (reply p b S E k r s.2 keys.1 (if bit then m₁ else m₀) d).map (fun c =>
          (c,{s.1 with encs:=s.1.encs++[(c,d)]},s.2))
      else PMF.pure ([],s)
    | _,_ => PMF.pure ([],s)
  else real p (implementation p b S E) false q s

noncomputable def experiment (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k r : ℕ) (bit : Bool) (A : Machine 3) :=
  A.runWith (oracle p b S E k r bit) (ThresholdDec.paramsWord p) (({} : ThresholdDec.GameState),∅)

theorem real_experiment (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (bit : Bool) (A : Machine 3) :
    ThresholdDec.ccaExp p (implementation p b S E) false bit A =
      (experiment p b S E k 0 bit A).map (fun r => (r.1,r.2.1)) := by
  apply Relay.runWith_stateMap (oracle p b S E k 0 bit) _ Prod.fst _ (A.machine.runOracle A.time _) (({}:ThresholdDec.GameState),∅)
  intro q s
  simp [oracle,real,PMF.map_comp,Function.comp_def];exact (PMF.map_id _).symm

theorem middle_oracle (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (priv : SecretSharing.Secure (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S) :
    oracle p b S E k p.n false = oracle p b S E k p.n true := by
  classical
  funext q s
  have hn : p.n ≠ 0 := Nat.ne_of_gt (p.t_pos.trans_le p.t_le)
  simp only [oracle,hn,ite_false]
  split
  · split
    · split
      · next keys a b' d h =>
          simp only [Bool.false_eq_true,ite_false,ite_true]
          rw [middle_equal p b S E k width priv s.2 h.2.2.2.2 _ _ _ _ h.1 h.2.1]
      · rfl
    · rfl
  · rfl

theorem middle_experiment (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
    (k : ℕ) (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp p) S (ThresholdDec.IsMsg p) k)
    (priv : SecretSharing.Secure (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp p) S) (A : Machine 3) :
    experiment p b S E k p.n false A = experiment p b S E k p.n true A := by
  unfold experiment;rw [middle_oracle _ _ _ _ _ width priv]
end Foundations.GenericThresholdDecC.Hybrid
