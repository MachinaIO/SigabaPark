import Definitions.Def_Foundations_FSHistorySound

/-! # One interactive challenge for a bounded Fiat–Shamir soundness adversary
Guess the external-call index before the attack. At a fresh hash at that slot
send the framed statement and commitment before receiving a challenge. Install the
verifier's reply, resume the actual adversary, and return its response only if
it names that point and challenge. Language membership is tested by the game's
winning predicate. The prover uses only word equality and the bounded ROM. -/
namespace Foundations.FSOneSession
open Cslib SigabaNeo ROM SigmaProtocol FiatShamirROMSound FSSavedRun FSHistorySound
open scoped ENNReal
abbrev Saved := Cut Port ROM.State Candidate

def response (q : Port) (_ : ROM.State) (c : Word) (out : Candidate × ROM.State) : Option Word := do
  let (yw,t,z,d) ← out.1
  if q.2=encodeTuple [yw,t] ∧ c=d then some z else none

def Wins (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    : Set (Saved × FSMultiReplay.Reply) := {v |
  ∃ q s k z, ∃ y : R.Y, ∃ t, v.1=.inr (q,s,k) ∧ v.2.2=some z ∧
    q.2=encodeTuple [R.encY y,t] ∧ ¬R.InL y ∧ IsChal p v.2.1 ∧ Accepting p I y t v.2.1 z}

variable (h : ROM.Params) (R : Relation) (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)

noncomputable def slot (A : Machine 1) (input : Word) (j : ℕ) :=
  (pause (O h) (client A input) empty j).bind fun cut =>
    (FSMultiReplay.row h.outLen (FSSavedRows.cont (O h) (fresh h) install response cut)).map (cut,·)

noncomputable def interaction (k : ℕ) (A : Machine 1) (input : Word) :=
  (Probability.PMF.uniformOfFintype (Fin (2^k))).bind fun i => slot h A input i.val

theorem names {A : Machine 1} {input : Word} {hist : Hist}
    (mem : hist ∈ (walk (O h) (client A input) empty).support)
    (win : forgery h R p I hist.1.1) (dummy : Word) (m : ℕ) (cap : A.time+1 ≤ m) :
    ∃ i : Fin m, FSSavedRows.view (fresh h) response dummy (observe i.val hist) ∈ Wins R p I := by
  have hm : hist.1 ∈ (execution h A input).support := by
    rw [show execution h A input = (walk (O h) (client A input) empty).map Prod.fst from (erase ..).symm]
    exact (PMF.mem_support_map_iff ..).mpr ⟨hist,mem,rfl⟩
  cases e : hist.1.1 with
  | none => simp [e,forgery] at win
  | some yz =>
    rcases yz with ⟨yw,t,z,c⟩
    rw [e] at win
    obtain ⟨fit,y,rfl,bad,hc,acc⟩ := win
    have inTab := member h A input _ hm e fit
    rcases origin h _ _ hist mem _ _ inTab with emptyHit | ⟨fr,hmf,addr,ans,ok⟩
    · cases emptyHit
    · obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hmf
      have lt := (List.getElem?_eq_some_iff.mp hn).1
      have bound := length_le (O h) (client_bounded A input) empty hist mem
      refine ⟨⟨n,by omega⟩,fr.1.1,fr.1.2.1,fr.1.2.2,z,y,t,?_,?_,addr,bad,?_,?_⟩
      all_goals simp [observe,hn,FSSavedRows.view,ok,response,e,addr,ans,hc,acc]

theorem sum_bound (A : Machine 1) (input : Word) (m : ℕ) (cap : A.time+1 ≤ m) :
    (execution h A input).toOuterMeasure {r | forgery h R p I r.1} ≤
      ∑ i : Fin m, (slot h A input i.val).toOuterMeasure (Wins R p I) := by
  let W := walk (O h) (client A input) empty
  let paths := FSSavedRows.paths (O h) (fresh h) response h.outLen m (client A input) empty
  have cover : W.toOuterMeasure {r | forgery h R p I r.1.1} ≤
      paths.toOuterMeasure {v | ∃ i, v i ∈ Wins R p I} := by
    rw [show paths=W.bind (fun r => (uniformWord h.outLen).map fun d => fun i : Fin m =>
      FSSavedRows.view (fresh h) response d (observe i.val r)) from rfl,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_apply]
    apply ENNReal.tsum_le_tsum
    intro r
    by_cases mem : r ∈ W.support
    · by_cases win : forgery h R p I r.1.1
      · rw [Set.indicator_of_mem (show r ∈ {r : Hist | forgery h R p I r.1.1} from win),
          PMF.toOuterMeasure_map_apply]
        have full : (uniformWord h.outLen).toOuterMeasure
            {d | ∃ i : Fin m, FSSavedRows.view (fresh h) response d (observe i.val r) ∈ Wins R p I}=1 :=
          (PMF.toOuterMeasure_apply_eq_one_iff ..).mpr (fun d _ => names h R p I mem win d m cap)
        change W r ≤ W r * (uniformWord h.outLen).toOuterMeasure {d | ∃ i : Fin m, FSSavedRows.view (fresh h) response d (observe i.val r) ∈ Wins R p I}
        rw [full,mul_one]
      · rw [Set.indicator_of_notMem (show r ∉ {r : Hist | forgery h R p I r.1.1} from win)]
        exact zero_le
    · simp [(PMF.apply_eq_zero_iff _ _).mpr mem,Set.indicator_apply]
  rw [show execution h A input = W.map Prod.fst from (erase ..).symm,PMF.toOuterMeasure_map_apply]
  apply cover.trans
  rw [show {v : Fin m → Saved × FSMultiReplay.Reply | ∃ i, v i ∈ Wins R p I} =
      ⋃ i : Fin m, {v | v i ∈ Wins R p I} by ext; simp]
  apply (MeasureTheory.measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply Finset.sum_le_sum
  intro i _
  change paths.toOuterMeasure ((fun v => v i) ⁻¹' (Wins R p I)) ≤ _
  rw [← PMF.toOuterMeasure_map_apply,FSSavedRows.marginal (O h) (fresh h) install response _ _ (draw h)]
  exact le_rfl

theorem reduction (A : Machine 1) (input : Word) (k : ℕ) (cap : A.time+1 ≤ 2^k) :
    (execution h A input).toOuterMeasure {r | forgery h R p I r.1} ≤
      (2^k : ℕ)*(interaction h k A input).toOuterMeasure (Wins R p I) := by
  apply (sum_bound h R p I A input _ cap).trans
  rw [interaction,PMF.toOuterMeasure_bind_apply,tsum_fintype,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Probability.PMF.uniformOfFintype_apply,Fintype.card_fin,← mul_assoc,ENNReal.mul_inv_cancel]
  · simp
  · exact_mod_cast Nat.ne_of_gt (by positivity : 0<2^k)
  · simp

/-- Before the verifier chooses its challenge the prover has already committed
to the query address carried by its paused state. -/
noncomputable def start (A : Machine 1) (input : Word) (k : ℕ) : PMF Saved :=
  (Probability.PMF.uniformOfFintype (Fin (2^k))).bind fun i =>
    pause (O h) (client A input) empty i.val

noncomputable def verifierSession (A : Machine 1) (input : Word) (k : ℕ) :=
  (start h A input k).bind fun cut =>
    (FSMultiReplay.row p.chalLen (FSSavedRows.cont (O h) (fresh h) install response cut)).map (cut,·)

/-- The stable ROM soundness experiment loses at most ceil(log₂(time+1)) bits to one
interactive session. The second phase uses the actual verifier challenge length. -/
theorem stable (params : NIProof.Params) (J : ROMNIProof.Implementation)
    (law : FiatShamirROMVerifierLaw.Law h R p I params J) (len : h.outLen=p.chalLen) (A : Machine 1) :
    let k := Nat.clog 2 (A.time+1)
    (ROMNIProof.experiment h R params J A).toOuterMeasure
      {r | r.2=[true] ∧ ∃ a : R.Y, r.1=some (R.encY a) ∧ ¬R.InL a} ≤
      (2^k : ℕ)*(verifierSession h p A (NIProof.paramsWord R params) k).toOuterMeasure (Wins R p I) := by
  dsimp only
  rw [FiatShamirROMVerifierLaw.experiment h R p I params J law A]
  simpa only [interaction,slot,verifierSession,start,PMF.bind_bind,len] using
    reduction h R p I A (NIProof.paramsWord R params) _ (Nat.le_pow_clog one_lt_two _)

end Foundations.FSOneSession
