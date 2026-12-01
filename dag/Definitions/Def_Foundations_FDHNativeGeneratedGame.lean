import Definitions.Def_Foundations_FDHNativeSigningJournal

/-! # Genuine generated-key FDH forgery and the adaptive image-only reduction
The hypotheses identify the primitive key generator, signer and verifier.
The real interface and the reduction use the same native adversary.
The public pivot index is chosen before keys, private coins and messages. -/
namespace Foundations.FDHNativeGeneratedGame
open Classical SigabaNeo Cslib ROM FDHROM FDHNativeSigningJournal FDHGeneratedSlotLoss
open FDHAdaptiveVerification FDHAdaptiveGuess

def Verification (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (pk : Word) (f : Word → Word) : Prop :=
  ∀ m,Signature.IsMsg p m → ∀ sg s,(ROMSignature.verify h p i pk m sg s).map Prod.fst =
    if sg.length=h.outLen then (ROM.hash h true m s).map (fun z => encBit (decide (f sg=z.1)))
    else PMF.pure [false]

noncomputable def endNative (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (pk : Word) (r : Word × Joint) : PMF Signature.Outcome :=
  match decodeArgs 2 r.1 with
  | some [m,sg] => (ROMSignature.verify h p i pk m sg r.2.2).map fun v => (some (m,sg),r.2.1,v.1)
  | _ => PMF.pure (none,r.2.1,[])

theorem endScore (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (pk : Word) (f inv : Word → Word) (verify : Verification h p i pk f)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (r : Word × Joint) (log : CorrectLog r.2) :
    (endNative h p i pk r).map (fun z => decide (Signature.Wins p z)) =
      (ProbOracleComp.runWith (real h (allowed p) inv) (finish h (allowed p) f r.1) r.2.2).map
        (fun z => decide (wins z)) := by
  unfold endNative finish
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
      · have ver := verify m good sg r.2.2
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
      · have ver := verify m good sg r.2.2
        simp only [if_neg len] at ver
        rw [ver]
        simp [allowed,good,len,ProbOracleComp.runWith_pure,Signature.Wins,wins,accepted]
    · simp [allowed,good,ProbOracleComp.runWith_pure,PMF.map_comp,Signature.Wins,wins,accepted,
        Function.comp_def]
      exact PMF.map_const ..
  next => simp [ProbOracleComp.runWith_pure,Signature.Wins,wins,accepted]

theorem conditional (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (k : Word × Word) (f inv : Word → Word) (sg : Signing h p i k.2 inv) (ver : Verification h p i k.1 f)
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
  rw [←project h p i k.2 inv sg room A input,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  exact endScore h p i k.1 f inv ver room r
    (ProbOracleComp.runWith_invariant (port h p i k.2) CorrectLog (keep h p i k.2 inv sg)
      _ ([],empty) rfl _ _ hr)

theorem loss (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (kg : PMF (Word × Word)) (gen : ROMSignature.keyGen h p i empty=kg.map (fun k => (k,empty)))
    (f inv : (Word × Word) → Word → Word)
    (methods : ∀ k∈kg.support,Signing h p i k.2 (inv k) ∧ Verification h p i k.1 (f k) ∧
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
    exact conditional h p i k (f k) (inv k) (methods k hk).1 (methods k hk).2.1 room A
  have evt := congrArg (fun d : PMF Bool => d.toOuterMeasure {true}) joint
  simp only [measureScore] at evt
  exact congrArg ENNReal.toReal evt
end Foundations.FDHNativeGeneratedGame
