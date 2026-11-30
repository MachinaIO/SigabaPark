import Definitions.Def_Foundations_FSReplayBridge

/-! # Stable Fiat–Shamir forgery versus extraction in the random-oracle model
The verification premise is local to one signature, public key and incoming cache.
Honest signing transcripts drive the fresh signing game. The native forger runs twice
with the same private coins and signing samples when extracting the witness. -/
namespace Foundations.FSForgeExtraction
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming FiatShamirROMSigning
open FSSignatureReplay FSReplayBridge FSClockedReplay Probability
open Cslib.Crypto.Protocols.SigmaProtocol.ForkingReduction
open scoped ENNReal Real

variable {R : Relation} (ps : Signature.Params) (p : SigmaProtocol.Params)
    (I : SigabaNeo.Impl SigmaProtocol.sig) (y : R.Y)

open Classical in
noncomputable def verdict (m t z : Word) (s : Cache) : PMF Bool :=
  (memoize (fun _ => uniformWord p.chalLen) (coordinate m t) s.1).map fun r =>
    decide (Signature.IsMsg ps m ∧ Accepting p I y t r.1 z) && decide (m ∉ s.2)

noncomputable def score (out : Word) (s : Cache) :=
  let v := FSClockedReplay.candidate out
  verdict ps p I y v.1 v.2.1 v.2.2 s

theorem typed_end (out : Word) (s : VCache p) :
    finishGame (check ps p I y) (FSClockedReplay.candidate out,s) = score ps p I y out (erase s) := by
  unfold finishGame score
  generalize FSClockedReplay.candidate out = v
  rcases v with ⟨m,t,z⟩
  unfold verdict
  dsimp only
  rw [← digest p (coordinate m t) s]
  by_cases mlog : m ∈ s.2 <;> simp [check,PMF.map_comp,Function.comp_def,erase,mlog]

/-- The verification tape rejects malformed signatures and, on canonical signatures,
accepts only when the shared ROM challenge gives an accepting conversation. -/
def VerifyLaw (cap : ℕ) (J : ROMSignature.Implementation) := ∀ m sg s,
  (ROMSignature.verify ⟨cap,p.chalLen⟩ ps J (R.encY y) m sg s).toOuterMeasure {r | r.1=[true]} ≤
  match decodeArgs 2 sg with
  | some [t,z] => (memoize (fun _ => uniformWord p.chalLen) (coordinate m t) s.table).toOuterMeasure
      {r | Accepting p I y t r.1 z}
  | _ => 0

theorem end_bound (cap : ℕ) (J : ROMSignature.Implementation) (law : VerifyLaw ps p I y cap J)
    (r : Word × FiatShamirROMSigning.S) :
    (finish ⟨cap,p.chalLen⟩ ps J (R.encY y) r).toOuterMeasure {o | Signature.Wins ps o} ≤
    score ps p I y r.1 (forget r.2) true := by
  classical
  unfold FiatShamirROMSigning.finish score FSClockedReplay.candidate FiatShamirROMSound.candidate
  cases e : decodeArgs 2 r.1 with
  | none => simp [PMF.toOuterMeasure_pure_apply,Signature.Wins]
  | some xs =>
    rcases xs with _ | ⟨m,_ | ⟨sg,_ | ⟨v,rest⟩⟩⟩ <;>
      try { simp [PMF.toOuterMeasure_pure_apply,Signature.Wins]; done }
    rw [PMF.toOuterMeasure_map_apply]
    by_cases eligible : Signature.IsMsg ps m ∧ m ∉ r.2.1.map Prod.fst
    · have event : ((fun x : Word × ROM.State => (some (m,sg),r.2.1,x.1)) ⁻¹' {o | Signature.Wins ps o}) =
          {x | x.1=[true]} := by
        ext a
        change (Signature.IsMsg ps m ∧ a.1=[true] ∧ m ∉ r.2.1.map Prod.fst) ↔ a.1=[true]
        exact ⟨fun a => a.2.1,fun h => ⟨eligible.1,h,eligible.2⟩⟩
      rw [event]
      specialize law m sg r.2.2
      cases e' : decodeArgs 2 sg with
      | none =>
        rw [e'] at law
        exact law.trans zero_le
      | some fields =>
        rw [e'] at law
        rcases fields with _ | ⟨t,_ | ⟨z,_ | ⟨v,rest⟩⟩⟩ <;> try exact law.trans zero_le
        simp only [Bind.bind,Option.bind,e',Option.pure_def,Option.getD_some]
        change _ ≤ (verdict ps p I y m t z (forget r.2)) true
        rw [verdict,← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
        apply law.trans
        apply MeasureTheory.OuterMeasure.mono
        intro a ha
        have fresh : m ∉ (forget r.2).2 := by simpa only [forget,List.mem_reverse] using eligible.2
        change (decide (Signature.IsMsg ps m ∧ Accepting p I y t a.1 z) && decide (m ∉ (forget r.2).2))=true
        change Accepting p I y t a.1 z at ha
        simp only [eligible.1, ha, and_self, decide_true, decide_eq_true fresh, Bool.and_self]
    · have emptyEvent : ((fun x : Word × ROM.State => (some (m,sg),r.2.1,x.1)) ⁻¹' {o | Signature.Wins ps o}) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr (fun a ha => eligible ⟨ha.1,ha.2.2⟩)
      simp [emptyEvent]

theorem fixed (cap : ℕ) (J : ROMSignature.Implementation) (D : PMF (Sample p)) (A : Machine 2)
    (law : VerifyLaw ps p I y cap J) :
    ((A.runWith (FSEavesdropSigning.eavesdrop p ⟨cap,p.chalLen⟩ ps (D.map words))
      (FSClockedReplay.input ps y) ([],empty)).bind (finish ⟨cap,p.chalLen⟩ ps J (R.encY y))).toOuterMeasure
        {o | Signature.Wins ps o} ≤ (freshGame ps p I y cap A D) true := by
  rw [PMF.toOuterMeasure_bind_apply]
  have e := FSReplayBridge.execution ps p cap D A (FSClockedReplay.input ps y)
  have mass := congrArg (fun μ => (PMF.bind μ (fun r => score ps p I y r.1 r.2)) true) e
  simp only [PMF.bind_map,Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,PMF.bind_apply] at mass
  unfold freshGame
  rw [PMF.bind_apply]
  simp only [typed_end]
  apply le_trans _ mass.le
  apply ENNReal.tsum_le_tsum
  intro r
  exact mul_le_mul' le_rfl (end_bound ps p I y cap J law r)

noncomputable def simSource : PMF (Sample p) :=
  (Probability.PMF.uniformOfFintype (Challenge p)).bind fun c =>
    (simulate p I y (List.ofFn c)).map fun tz => (tz.1,c,tz.2)

theorem sim_sign (s : ROM.State) (m : Word) :
    ((simSource p I y).map fun (t,c,z) => result s m (t,z) (List.ofFn c)) =
    simulated p I y s m := by
  simp [simSource,simulated,uniformWord,BitString.uniformList,PMF.map_bind,PMF.bind_map,
    PMF.map_comp,Function.comp_def]

noncomputable def extraction (cap : ℕ) (A : Machine 2) :=
  invert ps p I y (seeds p A (bank p A (simSource p I y)))
    (fun s => client p cap A (FSClockedReplay.input ps y) s.1) Prod.snd A.time

noncomputable def extracted (cap : ℕ) (A : Machine 2) :=
  (extraction ps p I y cap A).toOuterMeasure {v | ∃ w, v=some w ∧ R.IsWitWord w y}

theorem simulated_fixed (cap : ℕ) (J : ROMSignature.Implementation) (A : Machine 2)
    (law : VerifyLaw ps p I y cap J) :
    ((A.runWith (fun q (s : FiatShamirROMSigning.S) => if q.1=0 then
      if Signature.IsMsg ps q.2 then (simulated p I y s.2 q.2).map fun v => (v.1,s.1++[(q.2,v.1)],v.2)
      else PMF.pure ([],s) else (ROM.hash ⟨cap,p.chalLen⟩ true q.2 s.2).map fun v => (v.1,s.1,v.2))
      (FSClockedReplay.input ps y) ([],empty)).bind (FiatShamirROMSigning.finish ⟨cap,p.chalLen⟩ ps J (R.encY y))).toOuterMeasure
      {o | Signature.Wins ps o} ≤ freshGame ps p I y cap A (simSource p I y) true := by
  have eq : (fun q (s : FiatShamirROMSigning.S) => if q.1=0 then
      if Signature.IsMsg ps q.2 then (simulated p I y s.2 q.2).map fun v => (v.1,s.1++[(q.2,v.1)],v.2)
      else PMF.pure ([],s) else (ROM.hash ⟨cap,p.chalLen⟩ true q.2 s.2).map fun v => (v.1,s.1,v.2)) =
      FSEavesdropSigning.eavesdrop p ⟨cap,p.chalLen⟩ ps ((simSource p I y).map words) := by
    funext q s
    by_cases op : q.1=0 <;> by_cases msg : Signature.IsMsg ps q.2 <;>
      simp [FSEavesdropSigning.eavesdrop,op,msg,← sim_sign p I y,PMF.map_comp,Function.comp_def,words]
  rw [eq]
  exact fixed ps p I y cap J (simSource p I y) A law

/-- Stable ROM EUF-CMA for every clocked adversary, with the signature-programming loss
and the forking bound for its public-key-only extractor. The remaining cost of compiling
and clocking the replay host is separate from this advantage theorem. -/
theorem stable (cap : ℕ) (J : ROMSignature.Implementation) (K : PMF (R.X × R.Y))
    (sk : R.X × R.Y → Word) (kg : KeyLaw ⟨cap,p.chalLen⟩ ps J K sk)
    (sign : SignLaw p I ⟨cap,p.chalLen⟩ ps J K sk) (valid : ∀ xy ∈ K.support, R.rel xy.1 xy.2)
    (δ η : ℝ≥0∞) (unpred : Unpredictable (R := R) p I δ)
    (approx : ∀ xy ∈ K.support, ∀ c, IsChal p c →
      CloseTo (honestGiven p I xy.1 xy.2 c) (simulate p I xy.2 c) η)
    (fits : ∀ xy ∈ K.support, ∀ m, Signature.IsMsg ps m → ∀ ts ∈ (commit p I xy.1 xy.2).support,
      (coordinate m ts.1).length ≤ cap)
    (ver : ∀ xy ∈ K.support, VerifyLaw ps p I xy.2 cap J) (ss : SpecialSound R p I)
    (A : Machine 2) (Q k : ℕ)
    (total : ∀ xy ∈ K.support, (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)).IsQueryBounded Q)
    (signs : ∀ xy ∈ K.support, OracleComp.IsCostBounded (Sum.elim (fun _ => 0) proofCost)
      (A.machine.runOracle A.time (FSClockedReplay.input ps xy.2)) k) :
    (ROMSignature.forgeExp ⟨cap,p.chalLen⟩ ps J none A).toOuterMeasure {o | Signature.Wins ps o} ≤
      (∑' xy, K xy * ENNReal.ofReal ((A.time+1 : ℕ)/(2:ℝ)^p.chalLen +
        √((A.time+1 : ℕ)*(extracted ps p I xy.2 cap A).toReal))) + k*(Q*δ+η) := by
  apply (FiatShamirROMSigning.stable_hybrid p I _ ps J K sk kg sign valid rfl δ η unpred approx fits A Q k
    total signs {o | Signature.Wins ps o}).trans
  apply add_le_add _ le_rfl
  unfold simulatedGame
  rw [PMF.bind_map,PMF.toOuterMeasure_bind_apply]
  apply ENNReal.tsum_le_tsum
  intro xy
  by_cases mem : xy ∈ K.support
  · apply mul_le_mul' le_rfl
    apply (simulated_fixed ps p I xy.2 cap J A (ver xy mem)).trans
    have b := FSClockedReplay.fresh_inversion ps p I xy.2 cap A ss (simSource p I xy.2)
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr b
  · simp [(PMF.apply_eq_zero_iff _ _).mpr mem]

end Foundations.FSForgeExtraction
