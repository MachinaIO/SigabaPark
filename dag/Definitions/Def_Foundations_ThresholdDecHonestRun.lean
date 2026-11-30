import Definitions.Def_Foundations_ThresholdDecServerView
import Definitions.Def_Foundations_ThresholdDecHonestGap

/-! # The honest-target transcript of the key-averaged CCA game -/
namespace Foundations.GenericThresholdDecC.KeyAverage
open SigabaNeo Cslib Threshold
open GenericThresholdSig (Word Key)
open GenericThresholdDec (pack sp words serverKey)
open Adaptive (Private Phase)
open ThresholdOracleProjection (observe adaptive)

noncomputable def projectLog (p : ThresholdDec.Params) (j : Fin p.n) (log : List (Word × Word)) : Hybrid.ChallengeLog :=
  log.map (fun z => ((decodeTuple p.n z.1).getD j [],z.2))

noncomputable def visible (p : ThresholdDec.Params) (j : Fin p.n) (s : Session p) : Option (Private × List Word) :=
  let log := projectLog p j s.2
  match s.1 with
  | none => some ((.fresh,log),log.map Prod.fst)
  | some L => if j.val+1 ∈ L.val then none else some ((.active L.val,log),log.map Prod.fst)

def alive (s : Private × List Word) := if s.1.1=Phase.aborted then none else some s

noncomputable def stopped (O : Fin 3 × Word → StateT (Private × List Word) PMF Word)
    (q : Fin 3 × Word) : StateT (Option (Private × List Word)) PMF Word :=
  fun s => match s with
  | none => PMF.pure ([],none)
  | some z => (O q z).map (fun y => (y.1,alive y.2))

theorem projected_challenge (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (bit : Bool) (L : SetAt p) (pk m d : Word)
    (log : List (Word × Word)) (honest : j.val+1 ∉ L.val) :
    (Hybrid.reply p b S E k (if bit then j.val+1 else j.val) L pk m d).map
      (fun c => (observe (visible p j) (c,some L,log++[(c,d)]))) =
    (Adaptive.idealEnc p b S E k j pk bit L m d (projectLog p j log) ((projectLog p j log).map Prod.fst)).map
      (fun r => some (r.1,(Phase.active L,r.2.1),r.2.2)) := by
  unfold Hybrid.reply Adaptive.idealEnc
  rw [PMF.map_bind,PMF.map_bind]
  apply congrArg;funext w
  rw [PMF.map_comp,PMF.map_comp]
  rw [PMF.map,PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro cs hcs
  have hn : cs.length=p.n := by
    unfold Hybrid.batch at hcs
    rw [List.ofFn_eq_map] at hcs
    simpa using (GenericThresholdSig.seq_valid _ (fun _ _ => True) _ (by intros;trivial) cs hcs).1
  have dec : decodeTuple p.n (encodeTuple cs)=cs := hn ▸ decodeTuple_encodeTuple cs
  simp [visible,observe,projectLog,dec,honest,Function.comp_def]

theorem projection_step (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer bit : Bool) (ks : List Key)
    (hn : ks.length=p.n) (hk : ∀ z ∈ ks,z ∈ (PKE.keyGen b E).support) (q : Fin 3 × Word) (s : Session p) :
    let K := pack ks
    let O := Adaptive.ideal p b S E k j K.1 K.2.2 (secret p ks hn) outer bit
    (session p b S E k (if bit then j.val+1 else j.val) outer K q s).map (observe (visible p j)) =
      (stopped O q (visible p j s)).map (observe id) := by
  classical
  intro K O
  rcases s with ⟨_|L,log⟩
  · by_cases hs : q.1=ThresholdDec.setupOp
    · cases e : decodeSet q.2 with
      | none => simp [session,visible,stopped,O,Adaptive.ideal,Adaptive.route,hs,e,observe,alive]
      | some L =>
        by_cases valid : IsIndexSet p.n (p.t-1) L <;> by_cases bad : j.val+1 ∈ L <;>
          simp [session,visible,stopped,O,Adaptive.ideal,Adaptive.route,hs,e,valid,bad,observe,alive,K,pack]
    · simp [session,visible,stopped,O,Adaptive.ideal,Adaptive.route,hs,observe,alive]
  · by_cases bad : j.val+1 ∈ L.val
    · simp only [session,visible,bad,ite_true,stopped,PMF.pure_map,observe,Option.map_none,id_eq]
      apply Glue.map_eq_pure_of_support
      intro y hy
      simp [observe,visible,active_remains _ _ _ _ _ _ _ _ _ _ _ y hy,bad]
    · by_cases hs : q.1=ThresholdDec.setupOp
      · simp [session,active,visible,stopped,O,Adaptive.ideal,Adaptive.route,hs,bad,observe,alive]
      · have adlog : (projectLog p j log).map Prod.snd=log.map Prod.snd := by
          simp [projectLog,List.map_map,Function.comp_def]
        by_cases he : q.1=ThresholdDec.encOp
        · rcases eq : decodeArgs 3 q.2 with _ | ⟨_|⟨a,_|⟨b',_|⟨d,_|⟨x,xs⟩⟩⟩⟩⟩
          all_goals simp [session,active,visible,stopped,O,Adaptive.ideal,Adaptive.route,hs,he,eq,bad,PMF.map_comp,Function.comp_def,alive,observe,
            show ThresholdDec.encOp ≠ ThresholdDec.setupOp by decide]
          by_cases hh : ThresholdDec.IsMsg p a ∧ ThresholdDec.IsMsg p b' ∧ a.length=b'.length ∧ ThresholdDec.IsAD p d
          · simpa [hh,PMF.map_comp,Function.comp_def,visible,observe,bad] using
              projected_challenge p b S E k j bit L K.1 (if outer then b' else a) d log bad
          · simp [hh,observe,visible,bad]
        · rcases eq : decodeArgs 2 q.2 with _ | ⟨_|⟨c,_|⟨d,_|⟨x,xs⟩⟩⟩⟩
          all_goals simp [session,active,visible,stopped,O,Adaptive.ideal,Adaptive.route,hs,he,eq,bad,adlog,PMF.map_comp,Function.comp_def,alive,observe]
          by_cases good : ThresholdDec.IsAD p d ∧ ∀ x, (x,d) ∉ log
          · have e := all_open p b S E ks hn hk c d good.1
            simp [good,PMF.map_comp,Function.comp_def,visible,observe,bad,← e,K]
          · simp [good,visible,observe,bad]

theorem honest_run (p : ThresholdDec.Params) (b : PKE.Params) (S : Impl SecretSharing.sig)
    (E : Impl PKE.sig) (k : ℕ) (j : Fin p.n) (outer bit : Bool) (ks : List Key)
    (hn : ks.length=p.n) (hk : ∀ z ∈ ks,z ∈ (PKE.keyGen b E).support)
    (width : FixedWidth words (sp p) S (ThresholdDec.IsMsg p) k) (legal : Adaptive.Domain p b S)
    (hc : PKE.Correct b E) (A : Machine 3) :
    let K := pack ks
    let raw := secret p ks hn
    let ids := fun i : Fin p.n => serverKey i.val (raw i)
    let hide := GenericThresholdSig.SecurityTrace.hidden j
    let O := Adaptive.handler p b S E k j K.1 (encodeTuple (List.ofFn (hide ids))) (hide raw) outer
        (PKE.ccaOracle b E false bit (share p.n K.1 (j+1)) (raw j))
    (A.runWith (session p b S E k (if bit then j.val+1 else j.val) outer K)
      (ThresholdDec.paramsWord p) (none,[])).map (observe (visible p j)) =
      (A.runWith O (ThresholdDec.paramsWord p) ((.fresh,[]),[])).map (observe alive) := by
  intro K raw ids hide O
  let J := Adaptive.ideal p b S E k j K.1 K.2.2 raw outer bit
  let R := stopped J
  let init : Private × List Word := ((.fresh,[]),[])
  have lift : A.runWith R (ThresholdDec.paramsWord p) (some init) =
      (A.runWith J (ThresholdDec.paramsWord p) init).map (fun y => (y.1,alive y.2)) := by
    apply Relay.runWith_stateMap J R alive _ (A.machine.runOracle A.time _) init
    intro q s
    by_cases h : s.1.1=.aborted
    · by_cases port : q.1=ThresholdDec.setupOp <;>
        simp [R,J,stopped,alive,h,Adaptive.ideal,Adaptive.route,port]
    · simp [R,alive,stopped,h]
  have proj := adaptive _ R (visible p j) (fun _ => True) (by intros;trivial)
    (by
      intro q y hy
      obtain rfl : y=([],none) := by simpa [R,stopped] using hy
      rfl)
    (fun q s _ => projection_step p b S E k j outer bit ks hn hk q s)
    (A.machine.runOracle A.time (ThresholdDec.paramsWord p)) (none,[]) trivial
  change _ = (A.runWith R (ThresholdDec.paramsWord p) (some init)).map (observe id) at proj
  rw [lift,PMF.map_comp] at proj
  have run := indexed_run p b S E k j ks hn hk outer bit width legal hc A
  change A.runWith O _ init=A.runWith J _ init at run
  rw [show (A.runWith O (ThresholdDec.paramsWord p) ((.fresh,[]),[])) = _ from run]
  exact proj

end Foundations.GenericThresholdDecC.KeyAverage
