import Definitions.Def_Foundations_FiatShamirROMSound
import Definitions.Def_Foundations_ElGamalStatementSigma

/-! # False encrypted-bit ballots in the shared ROM
Boneh–Shoup §20.3.1, equations (20.7)–(20.8). The external query is the framed pair
of the statement and the two branch commitments. The verifier checks the OR proof for the
unshifted ciphertext and the ciphertext shifted by the generator. Even an observer with
unbounded postprocessing gets at most one winning challenge per invalid ballot and commitment.
The typed encodings are injective. An invalid or out-of-domain proof never wins. -/
namespace Foundations.FiatShamirROMBallot
open SigabaNeo Cslib ROM ElGamalStatementSigma FiatShamirROMSound
open scoped ENNReal
variable {q : ℕ} [Fact q.Prime] {G C : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    [AddCommGroup C] [Fintype C] [DecidableEq C]
variable (g : G) (ι : C ↪ ZMod q) (yw : Cipher G ↪ Word) (tw : ((G × G) × (G × G)) ↪ Word)
    (cw : C ↪ Word) (zw : (C × ZMod q × ZMod q) ↪ Word)

def winsAt (u c : Word) : Prop := ∃ y t d z,
  u = encodeTuple [yw y,tw t] ∧ c = cw d ∧
  (¬ ∃ (r : ZMod q) (b : Bool), opens g r (if b then g else 0) y) ∧
  (bitP g ι).accept (choices g y) t d z

theorem unique_at {u c c' : Word} (h : winsAt g ι yw tw cw u c) (h' : winsAt g ι yw tw cw u c') :
    c = c' := by
  obtain ⟨y,t,d,z,rfl,rfl,bad,hz⟩ := h
  obtain ⟨y',t',d',z',eq,rfl,_,hz'⟩ := h'
  have fields := encodeTuple_injective eq
  simp only [List.cons.injEq,and_true] at fields
  obtain ⟨rfl,rfl⟩ := And.intro (yw.injective fields.1) (tw.injective fields.2)
  by_cases same : d=d'
  · rw [same]
  · exact (bad ((bit_relation g ι y).mp ⟨_,(bit_laws g ι).1 _ _ _ _ _ _ same hz hz'⟩)).elim

def forgery (h : ROM.Params) : Option (Word × Word × Word × Word) → Prop
  | none => False
  | some (y,t,z,c) => (encodeTuple [y,t]).length ≤ h.maxInput ∧
    ∃ a b d e, y=yw a ∧ t=tw b ∧ c=cw d ∧ z=zw e ∧
    (¬ ∃ (r : ZMod q) (v : Bool), opens g r (if v then g else 0) a) ∧
    (bitP g ι).accept (choices g a) b d e

theorem bound (h : ROM.Params) (A : Machine 1) (input : Word) :
    (execution h A input).toOuterMeasure {r | forgery g ι yw tw cw zw h r.1}
      ≤ (A.time+1 : ℕ) * ((1 : ℝ≥0∞)/2^h.outLen) := by
  let E := winsAt g ι yw tw cw
  have rare (u : Word) : (uniformWord h.outLen).toOuterMeasure {c | E u c} ≤ 1/2^h.outLen := by
    by_cases ex : ∃ c, E u c
    · obtain ⟨c,hc⟩ := ex
      have sub : {d | E u d} ⊆ {c} := fun d hd => unique_at g ι yw tw cw hd hc
      apply ((uniformWord h.outLen).toOuterMeasure.mono sub).trans
      change (uniformWord h.outLen).toOuterMeasure {c} ≤ _
      rw [PMF.toOuterMeasure_apply_singleton]; exact BitString.uniformList_apply_le _ _
    · push Not at ex
      simp [show {c | E u c} = ∅ from Set.eq_empty_iff_forall_notMem.mpr ex]
  rw [← (execution h A input).toOuterMeasure_apply_inter_support {r | forgery g ι yw tw cw zw h r.1}]
  apply le_trans ((execution h A input).toOuterMeasure.mono ?_) (table_bound h E _ rare _ _ (client_bounded A input))
  rintro r ⟨win,hr⟩
  simp only [execution,client,ProbOracleComp.runWith_bind,PMF.mem_support_bind_iff] at hr
  obtain ⟨a,_,ha⟩ := hr
  split at ha
  · rw [ProbOracleComp.runWith_pure,PMF.mem_support_pure_iff] at ha
    subst r; exact win.elim
  · rw [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query] at ha
    obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    obtain ⟨len,y,t,c,z,rfl,rfl,ce,rfl,bad,hz⟩ := win
    exact ⟨(_,v.1),hash_member h true _ _ len v hv,y,t,c,z,rfl,ce,bad,hz⟩

end Foundations.FiatShamirROMBallot
