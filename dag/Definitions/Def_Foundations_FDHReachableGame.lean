import Definitions.Def_Foundations_FDHDynamicGame
import Definitions.Def_Foundations_ROMHashImpl

/-! # FDH game loss on well-sized ROM tables
Starting with the empty table, public queries and honest signing preserve the
configured digest width. The signer and verifier laws therefore apply only
to tables with that invariant, including at the final verification query. -/
namespace Foundations.FDHReachableGame
open Classical SigabaNeo Cslib ROM FDHROM FDHSignatureExperiment FDHNativeSigningJournal
open FDHGeneratedSlotLoss FDHAdaptiveVerification FDHAdaptiveGuess FDHNativeGeneratedGame
open FDHDynamicSlot FDHDynamicExtraction FDHDynamicGame ROMHashImpl

def Signs (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (inv : Word → Word) : Prop :=
  ∀ m,Signature.IsMsg p m → ∀ s,Sized h s → ROMSignature.sign h p i sk m s=(ROM.hash h false m s).map (Prod.map inv id)

def Verifies (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (pk : Word) (f : Word → Word) : Prop :=
  ∀ m,Signature.IsMsg p m → ∀ sg s,Sized h s → (ROMSignature.verify h p i pk m sg s).map Prod.fst =
    if sg.length=h.outLen then (ROM.hash h true m s).map (fun z => encBit (decide (f sg=z.1)))
    else PMF.pure [false]

def Good (h : ROM.Params) (s : Joint) := CorrectLog s ∧ Sized h s.2

private theorem hashKeep (h : ROM.Params) (b : Bool) (q : Word) (s : State) (good : Sized h s)
    (r : Word × State) (hr : r∈(ROM.hash h b q s).support) : Sized h r.2 := by
  by_cases valid : q.length≤h.maxInput
  · exact (reply_size h b q s valid good r hr).2
  · simp [ROM.hash,valid] at hr
    subst r;cases b <;> simpa [Sized,record] using good

private theorem stepGood (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (inv : Word → Word) (sign : Signs h p i sk inv) (q : Fin 2 × Word)
    (s : Joint) (ok : Good h s) (a : Word) (t : Joint) (hr : (a,t)∈(port h p i sk q s).support) : Good h t := by
  obtain ⟨op,m⟩ := q
  fin_cases op
  · change (a,t)∈(signPort h p i none sk (0,m) s).support at hr
    by_cases good : Signature.IsMsg p m
    · simp only [port,Fin.lastCases_castSucc,signPort,Option.all_none,and_true,good,ite_true,sign m good s.2 ok.2,PMF.map_comp] at hr
      obtain ⟨z,hz,eq⟩ := (PMF.mem_support_map_iff ..).mp hr
      rw [←show ((s.1++[(m,inv z.1)]),z.2)=t from congrArg Prod.snd eq]
      refine ⟨?_,hashKeep h false m s.2 ok.2 z hz⟩
      change z.2.schemeLog=_
      simp [logStep h false m s.2 z hz,show s.2.schemeLog=_ from ok.1]
    · have eq : (a,t)=([],s) := by simpa [port,signPort,good] using hr
      rw [show t=s from congrArg Prod.snd eq];exact ok
  · change (a,t)∈((ROM.hash h true m s.2).map (fun z => (z.1,s.1,z.2))).support at hr
    obtain ⟨z,hz,eq⟩ := (PMF.mem_support_map_iff ..).mp hr
    rw [←show (s.1,z.2)=t from congrArg Prod.snd eq]
    exact ⟨(logStep h true m s.2 z hz).trans ok.1,hashKeep h true m s.2 ok.2 z hz⟩

private theorem projection (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (inv : Word → Word) (sign : Signs h p i sk inv)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) (input : Word) :
    (A.runWith (port h p i sk) input ([],empty)).map (Prod.map id Prod.snd) =
      A.runWith (real h (allowed p) inv) input empty := by
  apply ProbOracleComp.runWith_map_state_of_invariant _ _ Prod.snd (Good h) (stepGood h p i sk inv sign) _ _ (([],empty) : Joint) ⟨rfl,sized_empty h⟩
  intro q s ok
  obtain ⟨op,m⟩ := q
  fin_cases op
  · change (signPort h p i none sk (0,m) s).map (Prod.map id Prod.snd)=_
    by_cases good : Signature.IsMsg p m
    · simp [port,signPort,good,room m good,sign m good s.2 ok.2,PMF.map_comp,real,allowed,isPublic,Function.comp_def]
      rfl
    · simp [port,signPort,good,real,allowed,isPublic]
  · change ((ROM.hash h true m s.2).map _).map _=ROM.hash h true m s.2
    rw [PMF.map_comp];exact PMF.map_id _
private theorem terminal (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (pk : Word) (f inv : Word → Word) (verify : Verifies h p i pk f)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (r : Word × Joint) (log : CorrectLog r.2) (size : Sized h r.2.2) :
    (endNative h p i pk r).map (fun z => decide (Signature.Wins p z)) =
      (ProbOracleComp.runWith (real h (allowed p) inv) (finish h (allowed p) f r.1) r.2.2).map
        (fun z => decide (wins z)) := by
  unfold endNative FDHAdaptiveVerification.finish
  split
  next m sg parse =>
    have collapse : ((ROMSignature.verify h p i pk m sg r.2.2).map
        (fun v => ((some (m,sg),r.2.1,v.1) : Signature.Outcome))).map (fun z => decide (Signature.Wins p z)) =
        ((ROMSignature.verify h p i pk m sg r.2.2).map Prod.fst).map
          (fun v => decide (Signature.Wins p (some (m,sg),r.2.1,v))) := by simp only [PMF.map_comp];rfl
    rw [collapse]
    simp only [parse]
    by_cases good : Signature.IsMsg p m
    · by_cases len : sg.length=h.outLen
      · have ver := verify m good sg r.2.2 size
        simp only [if_pos len] at ver
        rw [ver,PMF.map_comp]
        simp only [allowed,good,decide_true,room m good,len,Bool.true_and,ite_true,ProbOracleComp.runWith_bind,
          ProbOracleComp.runWith_query,real,isPublic,PMF.map_bind,ProbOracleComp.runWith_pure,PMF.pure_map]
        rw [←PMF.bind_pure_comp]
        apply Probability.PMF.bind_congr_on_support
        intro z hz
        have same := logStep h true m r.2.2 z hz
        by_cases eq : f sg=z.1 <;> simp [Signature.Wins,good,encBit,wins,accepted,eq,same,
          show r.2.2.schemeLog=_ from log,Function.comp_def]
      · have ver := verify m good sg r.2.2 size
        simp only [if_neg len] at ver
        rw [ver]
        simp [allowed,good,len,ProbOracleComp.runWith_pure,Signature.Wins,wins,accepted]
    · simp [allowed,good,ProbOracleComp.runWith_pure,PMF.map_comp,Signature.Wins,wins,accepted,
        Function.comp_def]
      exact PMF.map_const ..
  next => simp [ProbOracleComp.runWith_pure,Signature.Wins,wins,accepted]

private theorem conditionalGame (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (k : Word × Word) (f inv : Word → Word) (sg : Signs h p i k.2 inv) (ver : Verifies h p i k.1 f)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) :
    let input := encodeTuple [Signature.paramsWord p,k.1]
    ((A.runWith (port h p i k.2) input ([],empty)).bind (endNative h p i k.1)).map
      (fun z => decide (Signature.Wins p z)) =
    (ProbOracleComp.runWith (real h (allowed p) inv) (verified h (allowed p) f A input) empty).map
      (fun z => decide (wins z)) := by
  intro input
  unfold verified
  rw [ProbOracleComp.runWith_bind,PMF.map_bind,PMF.map_bind]
  change _=(A.runWith (real h (allowed p) inv) input empty).bind _
  rw [←projection h p i k.2 inv sg room A input,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have ok := ProbOracleComp.runWith_invariant (port h p i k.2) (Good h) (stepGood h p i k.2 inv sg)
      _ ([],empty) ⟨rfl,sized_empty h⟩ _ _ hr
  exact terminal h p i k.1 f inv ver room r ok.1 ok.2

private theorem slotLoss (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (kg : PMF (Word × Word)) (gen : ROMSignature.keyGen h p i empty=kg.map (fun k => (k,empty)))
    (f inv : (Word × Word) → Word → Word)
    (methods : ∀ k∈kg.support,Signs h p i k.2 (inv k) ∧ Verifies h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) :
    ∃ j : Fin (A.time+1),prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ)*prob (kg.bind (fun k => (uniformWord h.outLen).bind fun x =>
        atSlot h (allowed p) (f k) accepted (some (f k x))
          (verified h (allowed p) (f k) A (encodeTuple [Signature.paramsWord p,k.1])) j empty)) (·=true) := by
  let input := fun k : Word × Word => encodeTuple [Signature.paramsWord p,k.1]
  obtain ⟨j,hj⟩ := FDHGeneratedSlotLoss.loss h (allowed p) kg f inv
    (fun k hk => (methods k hk).2.2.1) (fun k hk => (methods k hk).2.2.2) A input
  refine ⟨j,le_trans (le_of_eq ?_) hj⟩
  have joint : (ROMSignature.forgeExp h p i none A).map (fun z => decide (Signature.Wins p z)) =
      (kg.bind (fun k => ProbOracleComp.runWith (real h (allowed p) (inv k))
        (verified h (allowed p) (f k) A (input k)) empty)).map (fun z => decide (wins z)) := by
    unfold ROMSignature.forgeExp;rw [gen,PMF.bind_map,PMF.map_bind,PMF.map_bind]
    apply Probability.PMF.bind_congr_on_support
    intro k hk
    exact conditionalGame h p i k (f k) (inv k) (methods k hk).1 (methods k hk).2.1 room A
  have evt := congrArg (fun d : PMF Bool => d.toOuterMeasure {true}) joint
  simp only [measureScore] at evt
  exact congrArg ENNReal.toReal evt
theorem loss (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (kg : PMF (Word × Word)) (gen : ROMSignature.keyGen h p i empty=kg.map (fun k => (k,empty)))
    (f inv : (Word × Word) → Word → Word)
    (methods : ∀ k∈kg.support,Signs h p i k.2 (inv k) ∧ Verifies h p i k.1 (f k) ∧
      (uniformWord h.outLen).map (f k)=uniformWord h.outLen ∧ Function.LeftInverse (inv k) (f k))
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) :
    ∃ j : Fin (A.time+1),prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      (A.time+1 : ℕ)*prob (histories h p A kg f j) (inverts f) := by
  obtain ⟨j,hj⟩ := slotLoss h p i kg gen f inv methods room A
  refine ⟨j,hj.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  let tail := fun (v : (Word × Word) × Word × Word × FDHDynamicSlot.Store) =>
    (ProbOracleComp.runWith (FDHDynamicSlot.host h (allowed p) (f v.1) (f v.1 v.2.1))
      (finish h (allowed p) (f v.1) v.2.2.1) v.2.2.2).map (score accepted)
  have eq : (kg.bind (fun k => (uniformWord h.outLen).bind fun x =>
      FDHAdaptiveGuess.atSlot h (allowed p) (f k) accepted (some (f k x))
        (verified h (allowed p) (f k) A (encodeTuple [Signature.paramsWord p,k.1])) j empty)) =
      (histories h p A kg f j).bind tail := by
    simp only [histories,PMF.bind_bind,PMF.bind_map,Function.comp_apply,←replay,verified,
      ProbOracleComp.runWith_bind,PMF.map_bind,tail]
    rfl
  rw [eq]
  apply HashSign.prob_bind_le
  rintro ⟨k,x,r⟩ hr b hb rfl
  simp only [histories,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
  obtain ⟨k',_,x',_,r',hr',eq⟩ := hr
  cases eq
  obtain ⟨z,hz,win⟩ := (PMF.mem_support_map_iff ..).mp hb
  apply output h (allowed p) (f k) (f k x) r.1 r.2 _ z hz win
  exact ProbOracleComp.runWith_invariant _ FDHDynamicExtraction.Good (fun q s hs a t ht => FDHDynamicExtraction.keep h _ _ _ q s hs (a,t) ht)
    (A.machine.runOracle A.time _) (.waiting j,empty) (by simp [FDHDynamicExtraction.Good]) r.1 r.2 hr'
end Foundations.FDHReachableGame
