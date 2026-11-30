import Definitions.Def_Foundations_OneAssociatedStop
/-! Sum the success probabilities of actual stopped one-signature programs
over decryption-query positions in the rejection game. -/
namespace Foundations.OneAssociatedUnion
open Cslib SigabaNeo OneAssociatedCandidate OneAssociatedSemantic OneAssociatedStop OneAssociatedGame
open AuthenticatedRejection RejectionGuess
open scoped ENNReal

abbrev W := List Bool
abbrev Key := W × W
noncomputable def flag {α : Type} (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : Key)
    (b : Bool) (a : P 2 α) (cs : History) (f : Bool) :=
  (ProbOracleComp.runWith (marked (OneAssociatedGame.oracle p E M b k) true) a (cs,f)).toOuterMeasure CSKit.flagged

def OffDomain (p : Params) (M : Impl MAC.sig) (km : W) :=
  ∀ r : Entry, ¬ MAC.IsMsg p.mac (signed r).1 → MAC.accepts p.mac M km (signed r).1 r.t true=0

theorem honest_query (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : Key)
    (off : OffDomain p M k.2) (rs : List Entry) (w : W) :
    OneAssociatedForgery.queryWin p E M k rs w ≤ MAC.forgeryWins p.mac M k.2 (rs.reverse.map signed) (OneAssociatedWire.candidate w) true := by
  have h := OneAssociatedWire.bound p E M k rs w
  cases hw : OneAssociatedWire.parse w with
  | none => simpa only [hw,Option.elim_none,add_zero] using h
  | some r =>
    by_cases hr : MAC.IsMsg p.mac (signed r).1
    · simpa only [hw,Option.elim_some,hr,ite_true,add_zero] using h
    · simpa only [hw,Option.elim_some,hr,ite_false,off r hr,add_zero] using h

theorem avg_add {α : Type} (μ : PMF α) (g h : α → ℝ≥0∞) :
    avg μ (fun x => g x + h x) = avg μ g + avg μ h := by simp [avg,mul_add,ENNReal.tsum_add]

theorem first {α : Type} (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : Key) (b : Bool)
    (q : Fin 2 × W) (c : W → P 2 α) (cs : History) :
    flag p E M k b (.liftBind (.inr q) c) cs false ≤
      (((OneAssociatedGame.oracle p E M b k q cs).map (fun z => validReply q z.1)) true) +
      avg (OneAssociatedPrivacy.router p M k.2 (fun l r => Cipher.enc p.cipher E k.1 (if b then r else l)) q cs)
        (fun z => flag p E M k b (c z.1) z.2 false) := by
  let μ := marked (OneAssociatedGame.oracle p E M b k) true q (cs,false)
  have event : avg μ (fun z => if z.2.2 then 1 else 0) =
      (((OneAssociatedGame.oracle p E M b k q cs).map (fun z => validReply q z.1)) true) := by
    unfold μ marked
    rw [avg_map,PMF.map_apply]
    unfold avg
    apply tsum_congr
    intro z
    cases h : validReply q z.1 <;> simp [mark,h]
  rw [← event,← OneAssociatedPrivacy.step p E M k b q cs false,avg_map]
  change _ ≤ avg μ _ + avg μ _
  rw [← avg_add]
  unfold flag
  rw [Split.runWith_liftBind_inr,PMF.toOuterMeasure_bind_apply]
  apply avg_mono
  rintro ⟨w,cs',f⟩
  cases f with
  | false => simp
  | true => exact (ElGamal.outer_le_one _ _).trans (by simp)

noncomputable def chances {α : Type} (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : Key)
    (b : Bool) (a : P 2 α) (rs : List Entry) (j : ℕ) := OneAssociatedStop.trial p E M k.1 k.2 b a rs j

theorem signed_step {α : Type} (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : Key)
    (dom : Domain p E k.1) (b : Bool) (q : Fin 2 × W) (hq : q.1=0) (c : W → P 2 α) (rs : List Entry) (j : ℕ) :
    chances p E M k b (.liftBind (.inr q) c) rs j =
      match parse p q.2 (rs.map cipher) with
      | none => chances p E M k b (c []) rs j
      | some (l,r,d) => avg (Cipher.enc p.cipher E k.1 (if b then r else l)) (fun ct =>
          avg (MAC.sign p.mac M k.2 (encodeTuple [ct,d])) (fun t => chances p E M k b (c (encodeTuple [ct,t])) [⟨ct,t,d⟩] j)) := by
  unfold chances OneAssociatedStop.trial
  rw [select,if_pos hq]
  cases hp : parse p q.2 (rs.map cipher) with
  | none => rfl
  | some v =>
    obtain ⟨l,r,d⟩ := v
    obtain ⟨hl,hm,hr,_,hd⟩ := parsed p hp
    have he : rs=[] := by simpa using hl
    subst rs
    exact step_sign p E M _ _ dom b l r d hm hr hd c j

theorem union {α : Type} (p : Params) (E : Impl Cipher.sig) (M : Impl MAC.sig) (k : Key)
    (dom : Domain p E k.1) (off : OffDomain p M k.2) (b : Bool)
    {a : P 2 α} {n : ℕ} (limit : OracleComp.IsCostBounded RejectionGuess.charge a n) (rs : List Entry) :
    flag p E M k b a (rs.map cipher) false ≤ ∑ j ∈ Finset.range n, chances p E M k b a rs j := by
  induction limit generalizing rs with
  | pure a n =>
    simp [flag,ProbOracleComp.runWith_pure,PMF.toOuterMeasure_pure_apply,CSKit.flagged]
  | liftBind u c n bound ih =>
    rcases u with m|q
    · change flag p E M k b (.liftBind (.inl m) c) (rs.map cipher) false ≤ ∑ j ∈ Finset.range (n+0), chances p E M k b (.liftBind (.inl m) c) rs j
      have hs (j : ℕ) : chances p E M k b (.liftBind (.inl m) c) rs j =
          avg (ProbComp.unifOracle m) (fun i => chances p E M k b (c i) rs j) := by
        unfold chances OneAssociatedStop.trial
        rw [select,Split.runWith_liftBind_inl,PMF.bind_bind,PMF.bind_apply];rfl
      simp only [charge,Sum.elim_inl,Nat.add_zero,hs,← avg_sum]
      unfold flag
      rw [Split.runWith_liftBind_inl,PMF.toOuterMeasure_bind_apply]
      exact avg_mono _ (fun i => ih i rs)
    · change flag p E M k b (.liftBind (.inr q) c) (rs.map cipher) false ≤ ∑ j ∈ Finset.range (n+charge (.inr q)), chances p E M k b (.liftBind (.inr q) c) rs j
      apply (first p E M k b q c _).trans
      rw [router_eq]
      by_cases he : q.1=0
      · have hz : ((OneAssociatedGame.oracle p E M b k q (rs.map cipher)).map (fun z => validReply q z.1)) true=0 := by
          simp [validReply,he,PMF.map_const,PMF.pure_apply]
        simp only [hz,zero_add,he,ite_true,charge,Sum.elim_inr,Nat.add_zero,signed_step p E M k dom b q he]
        cases hp : parse p q.2 (rs.map cipher) with
        | none => simpa only [avg_pure] using ih [] rs
        | some val =>
          obtain ⟨l,r,d⟩ := val
          simp only [avg_bind,avg_map,← avg_sum]
          exact avg_mono _ (fun ct => avg_mono _ (fun t => ih (encodeTuple [ct,t]) [⟨ct,t,d⟩]))
      · have eq : q.1=1 := by omega
        have firstWin : ((OneAssociatedGame.oracle p E M b k q (rs.map cipher)).map (fun z => validReply q z.1)) true ≤
            chances p E M k b (.liftBind (.inr q) c) rs 0 := by
          obtain ⟨i,w⟩ := q
          dsimp only at eq
          subst i
          simp only [chances,OneAssociatedStop.trial,select,show (1 : Fin 2)≠0 by decide,ite_false,Nat.casesOn,
            ProbOracleComp.runWith_pure,PMF.pure_bind]
          change _ ≤ ((ProbOracleComp.runWith (MAC.signOracle p.mac M k.2) (pure (OneAssociatedWire.candidate w) : P 1 W) (rs.reverse.map signed)).bind _) true
          rw [ProbOracleComp.runWith_pure,PMF.pure_bind]
          simpa only [OneAssociatedForgery.queryWin,OneAssociatedGame.oracle,show (1 : Fin 2)≠0 by decide,ite_false] using honest_query p E M k off rs w
        simp only [he,ite_false,charge,Sum.elim_inr,avg_pure,Finset.sum_range_succ']
        apply (add_le_add firstWin (ih _ rs)).trans
        rw [add_comm]
        apply add_le_add_left
        apply Finset.sum_le_sum
        intro j _
        unfold chances OneAssociatedStop.trial
        rw [select,if_neg he]

end Foundations.OneAssociatedUnion
