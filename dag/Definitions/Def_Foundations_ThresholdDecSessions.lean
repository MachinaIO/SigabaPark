import Definitions.Def_Foundations_ThresholdDecKeyAverage

/-! # Fixed-key threshold CCA sessions, including the real hybrid -/
namespace Foundations.GenericThresholdDecC.KeyAverage
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word Key iid iid_support)
abbrev SetAt (p : ThresholdDec.Params) := {L : Finset ℕ // IsIndexSet p.n (p.t-1) L}
abbrev Session (p : ThresholdDec.Params) := Option (SetAt p) × List (Word × Word)

def restore (p : ThresholdDec.Params) (K : Keys) (s : Session p) : Hybrid.St :=
  (⟨s.1.map (fun _ => K),s.2⟩,(s.1.map Subtype.val).getD ∅)

open Classical in
noncomputable def active (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (K : Keys) (L : SetAt p) (q : Fin 3 × Word)
    (log : List (Word × Word)) : PMF (Word × Session p) :=
  let keep := PMF.pure (([] : Word),some L,log)
  if q.1=ThresholdDec.setupOp then keep else
    if q.1=ThresholdDec.encOp then
      match decodeArgs 3 q.2 with
      | some [a,b',d] =>
        if ThresholdDec.IsMsg p a ∧ ThresholdDec.IsMsg p b' ∧ a.length=b'.length ∧ ThresholdDec.IsAD p d then
          (Hybrid.reply p b S E k r L.val K.1 (if bit then b' else a) d).map (fun c => (c,some L,log++[(c,d)]))
        else keep
      | _ => keep
    else match decodeArgs 2 q.2 with
      | some [c,d] =>
        if ThresholdDec.IsAD p d ∧ d ∉ log.map Prod.snd then
          (ThresholdDec.decAt p (implementation p b S E) K.2.2 c d (Finset.Icc 1 p.n)).map
            (fun xs => (encodeTuple xs,some L,log))
        else keep
      | _ => keep

open Classical in
noncomputable def session (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (K : Keys) (q : Fin 3 × Word)
    (s : Session p) : PMF (Word × Session p) :=
  match s.1 with
  | some L => active p b S E k r bit K L q s.2
  | none =>
    if q.1=ThresholdDec.setupOp then match decodeSet q.2 with
      | some L =>
        if h : IsIndexSet p.n (p.t-1) L then
          PMF.pure (encodeTuple [K.1,K.2.1,encodeTuple (sharesAt p.n K.2.2 L)],some ⟨L,h⟩,s.2)
        else PMF.pure ([],s)
      | none => PMF.pure ([],s)
    else PMF.pure ([],s)

theorem encryption_zero (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (L : Finset ℕ) (ks : List Key)
    (hn : ks.length=p.n) (hk : ∀ z ∈ ks,z ∈ (PKE.keyGen b E).support)
    (m d : Word) (hm : ThresholdDec.IsMsg p m) (hd : ThresholdDec.IsAD p d) :
    ThresholdDec.enc p (implementation p b S E) (GenericThresholdDec.pack ks).1 m d =
      Hybrid.reply p b S E k 0 L (GenericThresholdDec.pack ks).1 m d := by
  rw [implementation,enc_eq,GenericThresholdDec.encryption_law p b S (base b E) ks m d hn (by simpa [base_gen] using hk) hm hd,Hybrid.start]
  rfl

theorem session_step (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (ks : List Key) (hn : ks.length=p.n)
    (hk : ∀ z ∈ ks,z ∈ (PKE.keyGen b E).support) (q : Fin 3 × Word) (s : Session p) :
    let K := GenericThresholdDec.pack ks
    eager p b S E k r bit K q (restore p K s) =
      (session p b S E k r bit K q s).map (fun y => (y.1,restore p K y.2)) := by
  classical
  intro K
  have diff : ThresholdDec.setupOp ≠ ThresholdDec.encOp := by decide
  have diff' := Ne.symm diff
  rcases s with ⟨_|L,log⟩
  · by_cases hs : q.1=ThresholdDec.setupOp
    · have he : q.1≠ThresholdDec.encOp := hs ▸ (by decide : ThresholdDec.setupOp ≠ ThresholdDec.encOp)
      cases h : decodeSet q.2 with
      | none => simp [eager,request,session,restore,Hybrid.oracle,Hybrid.real,ThresholdDec.ccaOracle,Hybrid.record,hs,he,h,diff,diff']
      | some L =>
        by_cases valid : IsIndexSet p.n (p.t-1) L <;>
          simp [eager,request,session,restore,Hybrid.oracle,Hybrid.real,ThresholdDec.ccaOracle,Hybrid.record,install,hs,he,h,valid,diff,diff']
    · by_cases he : q.1=ThresholdDec.encOp <;>
        simp [eager,request,session,restore,Hybrid.oracle,Hybrid.real,ThresholdDec.ccaOracle,Hybrid.record,hs,he,diff,diff']
  · by_cases hs : q.1=ThresholdDec.setupOp
    · have he : q.1≠ThresholdDec.encOp := hs ▸ (by decide : ThresholdDec.setupOp ≠ ThresholdDec.encOp)
      simp [eager,request,session,active,restore,Hybrid.oracle,Hybrid.real,ThresholdDec.ccaOracle,Hybrid.record,hs,he,diff,diff']
    · by_cases he : q.1=ThresholdDec.encOp
      · have base (a b' d : Word) (valid : ThresholdDec.IsMsg p a ∧ ThresholdDec.IsMsg p b' ∧ a.length=b'.length ∧ ThresholdDec.IsAD p d) :=
          encryption_zero p b S E k L ks hn hk (if bit then b' else a) d
            (by cases bit <;> simp [valid.1,valid.2.1]) valid.2.2.2
        rcases eq : decodeArgs 3 q.2 with _ | ⟨_|⟨a,_|⟨b',_|⟨d,_|⟨x,xs⟩⟩⟩⟩⟩
        all_goals first
          | (by_cases valid : ThresholdDec.IsMsg p a ∧ ThresholdDec.IsMsg p b' ∧ a.length=b'.length ∧ ThresholdDec.IsAD p d)
          | skip
        all_goals by_cases hr : r=0 <;>
          simp_all [eager,request,session,active,restore,Hybrid.oracle,Hybrid.real,ThresholdDec.ccaOracle,
            Hybrid.record,PMF.map_comp,Function.comp_def,L.property,K]
        all_goals split_ifs with v <;> simp_all [PMF.map_comp,Function.comp_def]
      · rcases eq : decodeArgs 2 q.2 with _ | ⟨_|⟨c,_|⟨d,_|⟨x,xs⟩⟩⟩⟩
        all_goals first
          | (by_cases valid : ThresholdDec.IsAD p d ∧ d ∉ log.map Prod.snd)
          | skip
        all_goals by_cases hr : r=0 <;>
          simp_all [eager,request,session,active,restore,Hybrid.oracle,Hybrid.real,ThresholdDec.ccaOracle,
            Hybrid.record,ThresholdDec.Forbidden,PMF.map_comp,Function.comp_def]
        all_goals split_ifs <;> simp [PMF.map_comp,Function.comp_def]

theorem run_sessions (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k r : ℕ) (bit : Bool) (A : Machine 3) :
    Hybrid.experiment p b S E k r bit A = (iid (PKE.keyGen b E) p.n).bind (fun ks =>
      (A.runWith (session p b S E k r bit (GenericThresholdDec.pack ks)) (ThresholdDec.paramsWord p) (none,[])).map
        (fun y => (y.1,restore p (GenericThresholdDec.pack ks) y.2))) := by
  rw [averaged]
  apply Probability.PMF.bind_congr_on_support
  intro ks hks
  obtain ⟨hn,hk⟩ := iid_support _ _ _ hks
  exact Relay.runWith_stateMap _ _ _ (session_step p b S E k r bit ks hn hk)
    (A.machine.runOracle A.time _) (none,[])

end Foundations.GenericThresholdDecC.KeyAverage
