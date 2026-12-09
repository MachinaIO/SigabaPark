import Definitions.Def_Foundations_ThresholdGapRawGame

/-! Before setup every unavailable or malformed service returns the empty
word. A successful request fixes a publicly chosen coalition before any keys
are sampled. This decomposition accommodates adaptive setup time. -/
namespace Foundations.ThresholdGapRawCold
open SigabaNeo Cslib Threshold ThresholdGapGames ThresholdGapPivot ThresholdGapRawServer ThresholdGapRawSetup
open ThresholdGapRawPause ThresholdGapRawGame ThresholdGapRawDispatch
variable (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig) (E : Impl PKE.sig)
abbrev Coalition (p : ThresholdDec.Params) := {L : Finset (Fin p.n) // L.card<p.t}
def fromNat (J : Finset ℕ) := Finset.univ.filter fun i : Fin p.n => index p.n i∈J
theorem roundtrip (J : Finset ℕ) (range : J⊆Finset.Icc 1 p.n) : (fromNat p J).map (index p.n)=J := by
  ext a
  constructor
  · intro h;obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h;exact (Finset.mem_filter.mp hi).2
  · intro h;obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (range h)
    let i : Fin p.n := ⟨a-1,by omega⟩
    have e : index p.n i=a := by change a-1+1=a;omega
    exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ h⟩,e⟩

noncomputable def detect (z : Query) : Option (Coalition p) :=
  if z.1=ThresholdDec.setupOp then
    match decodeSet z.2 with
    | some J => if h : J⊆Finset.Icc 1 p.n ∧ J.card<p.t then some ⟨fromNat p J,by
        have e := congrArg Finset.card (roundtrip p J h.1);rw [Finset.card_map] at e;omega⟩ else none
    | none => none
  else none

noncomputable def startReply (L : Finset (Fin p.n)) (ks : Word × Word × Word) :=
  encodeTuple [ks.1,ks.2.1,encodeTuple (sharesAt p.n ks.2.2 (L.map (index p.n)))]
noncomputable def first (I : Impl ThresholdDec.sig) (z : Query) : PMF (Word × State) :=
  match detect p z with
  | none => PMF.pure ([],{})
  | some L => (ThresholdDec.keyGen p I).map (fun ks => (startReply p L.val ks,install (initial p L.val) ks))

theorem coldStep (I : Impl ThresholdDec.sig) (z : Query) (bit : Bool) : decOracle p I bit z {}=first p I z := by
  classical
  rcases z with ⟨ch,w⟩
  by_cases st : ch=ThresholdDec.setupOp
  · cases h : decodeSet w with
    | none => simp [first,detect,decOracle,st,h,setup]
    | some J =>
      by_cases ok : J⊆Finset.Icc 1 p.n ∧ J.card<p.t
      · simp [first,detect,decOracle,st,h,setup,ok,startReply,initial,install,roundtrip p J ok.1]
      · simp [first,detect,decOracle,st,h,setup,ok]
  · have ne : ThresholdDec.encOp≠ThresholdDec.setupOp := by decide
    by_cases en : ch=ThresholdDec.encOp <;> simp [first,detect,decOracle,st,en,ne]

abbrev Branch (p : ThresholdDec.Params) := Sum Bool (Coalition p × (Word → Run Bool) × ℕ)
noncomputable def coldPrefix (I : Impl ThresholdDec.sig) : Run Bool → ℕ → PMF (Branch p)
  | .pure v,_ => PMF.pure (.inl v)
  | .liftBind (.inl n) f,j => (ProbComp.eval (ProbComp.unifFin n)).bind fun a => coldPrefix I (f a) j
  | .liftBind (.inr z) f,0 =>
    ((first p I z).bind fun w => ProbOracleComp.runWith (decOracle p I false) (f w.1) w.2).map (fun u => .inl u.1)
  | .liftBind (.inr z) f,j+1 =>
    match detect p z with
    | none => coldPrefix I (f []) j
    | some L => PMF.pure (.inr (L,f,j))

noncomputable def outcome (bit : Bool) : Branch p → PMF Bool
  | .inl v => PMF.pure v
  | .inr (L,k,j) => registeredGame p b S E L.val k j bit

theorem factor (bit : Bool) (A : Run Bool) (j : ℕ) :
    (splitRun p (GenericThresholdDecC.implementation p b S E) bit A j {}).map Prod.fst =
      (coldPrefix p (GenericThresholdDecC.implementation p b S E) A j).bind (outcome p b S E bit) := by
  let I := GenericThresholdDecC.implementation p b S E
  induction A using ProbOracleComp.induction generalizing j with
  | pure v =>
    rw [splitRun,show pause (pure v : Run Bool) j=pure (.inl v) from pause.eq_1 ..,
      show coldPrefix p I (pure v : Run Bool) j=PMF.pure (.inl v) from coldPrefix.eq_1 ..]
    simp [resume,outcome]
  | sample_bind n f ih =>
    change ((ProbOracleComp.runWith _ (ProbOracleComp.sample (ProbComp.unifFin n) >>= _) _).bind _).map _=
      ((ProbComp.eval _).bind _).bind _
    simp only [ProbOracleComp.runWith_sample_bind,PMF.bind_bind,PMF.map_bind]
    apply congrArg (PMF.bind _);funext r
    have h := ih r j
    rw [splitRun,PMF.map_bind] at h
    convert h using 1 <;> rfl
  | query_bind z f ih =>
    cases j with
    | zero =>
      change ((ProbOracleComp.runWith _ (pure (Sum.inr (z,f) : Saved Bool)) _).bind _).map _=_
      rw [ProbOracleComp.runWith_pure,PMF.pure_bind,resume,coldStep]
      change _=((_ : PMF (Bool × State)).map (fun u => Sum.inl u.1)).bind _
      simp only [PMF.bind_map,Function.comp_def,outcome,PMF.bind_pure_comp]
      rfl
    | succ j =>
      change ((ProbOracleComp.runWith _ (ProbOracleComp.query z >>= _) _).bind _).map _=_
      rw [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,coldStep]
      have unpack : coldPrefix p I (ProbOracleComp.query z >>= f) (j+1)=(match detect p z with
        | none => coldPrefix p I (f []) j
        | some L => PMF.pure (.inr (L,f,j))) := rfl
      rw [unpack]
      cases h : detect p z with
      | none =>
        simp only [first,h,PMF.pure_bind]
        change (splitRun p I bit (f []) j {}).map Prod.fst=(coldPrefix p I (f []) j).bind _
        exact ih [] j
      | some L =>
        simp only [first,h,PMF.bind_map,PMF.bind_bind,PMF.map_bind,Function.comp_def]
        change _=(PMF.pure (.inr (L,f,j) : Branch p)).bind _
        rw [PMF.pure_bind,outcome,registeredGame]
        simp only [splitRun,PMF.map_bind]
        rfl

end Foundations.ThresholdGapRawCold
