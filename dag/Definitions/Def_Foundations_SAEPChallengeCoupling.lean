import Definitions.Def_Foundations_OAEPPlusFreshChallenge
import CslibFrontier.Crypto.Game.CloseTo.UntilBad

/-! # Reprogramming a SAEP+ challenge after an adaptive history
Either challenge address ends in the same fresh seed. Projecting every
old table key onto its last seed-width bits bounds both conflicts by a
single table-size factor. The comparison retains the programmed table
and both query logs for any subsequent adaptive continuation. -/
namespace Foundations.SAEPChallengeCoupling
open Cslib Cslib.Probability Cslib.Interactive SigabaNeo ROM OAEPPlusROM
open scoped ENNReal

def suffix (k : ℕ) (x : Word) := x.drop (x.length-k)
def seeds (k : ℕ) (st : ROM.State) := (st.table.map (fun kv => suffix k kv.1)).toFinset

private theorem absent (k : ℕ) (st : ROM.State) (x : Word) (h : suffix k x ∉ seeds k st) :
    st.table.lookup x=none := by
  have keys : x∉st.table.map Prod.fst := by
    intro hx
    obtain ⟨kv,hkv,e⟩ := List.mem_map.mp hx
    exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨kv,hkv,congrArg (suffix k) e⟩))
  generalize st.table=xs at keys ⊢
  induction xs with
  | nil => rfl
  | cons kv xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at keys
    rw [List.lookup_cons,beq_false_of_ne keys.1];exact ih keys.2

noncomputable def fresh (w : Widths) (m r : Word) (st : ROM.State) : PMF (Word × ROM.State) :=
  let raw := uniformWord (params w).outLen
  raw.bind fun t => raw.map fun g =>
    (OTP.xorWord (m++t.take w.tag) (g.take (w.msg+w.tag))++r,
      OAEPPlusFreshChallenge.put false false r g
        (OAEPPlusFreshChallenge.put false true (m++r) t st))

theorem agree (w : Widths) (m r : Word) (st : ROM.State) (hm : m.length=w.msg)
    (hr : r.length=w.seed) (unused : r∉seeds w.seed st) :
    saepPad w m r st=fresh w m r st := by
  have suff (pre : Word) : suffix w.seed (pre++r)=r := by simp [suffix,hr]
  have miss₁ := absent w.seed st (false::true::(m++r)) (by
    change suffix w.seed (([false,true]++m)++r) ∉ _
    rw [suff];exact unused)
  have miss₂ := absent w.seed st (false::false::r) (by
    change suffix w.seed ([false,false]++r) ∉ _
    rw [suff];exact unused)
  have one := OAEPPlusFreshChallenge.assign w false true w.tag (m++r) st
    (by simp [params,hm,hr];omega) miss₁
  have two (t : Word) := OAEPPlusFreshChallenge.assign w false false (w.msg+w.tag) r
    (OAEPPlusFreshChallenge.put false true (m++r) t st)
    (by simp [params,hr];omega) (by simpa [OAEPPlusFreshChallenge.put,record,program,List.lookup] using miss₂)
  change ((call w false true w.tag (m++r) st).bind fun t =>
    (call w false false (w.msg+w.tag) r t.2).bind fun g =>
      PMF.pure (OTP.xorWord (m++t.1) g.1++r,g.2))=_
  rw [one,PMF.bind_map]
  simp [fresh,Function.comp_def,two,PMF.bind_map,PMF.map]

theorem adaptive {α : Type} (w : Widths) (m : Word) (st : ROM.State) (hm : m.length=w.msg)
    (next : Word × ROM.State → PMF α) :
    CloseTo ((uniformWord w.seed).bind fun r => (saepPad w m r st).bind next)
      ((uniformWord w.seed).bind fun r => (fresh w m r st).bind next)
      ((st.table.length : ℝ≥0∞)*(1/2^w.seed)) := by
  apply (CloseTo.bind_of_eq_on _ _ _ (seeds w.seed st : Set Word) ?_).mono
  · apply (BitString.toOuterMeasure_uniformList_finset_le ..).trans
    gcongr
    have hcard : (seeds w.seed st).card ≤ st.table.length := by
      unfold seeds
      exact (List.toFinset_card_le _).trans_eq (List.length_map ..)
    exact_mod_cast hcard
  · intro r hr h
    rw [agree w m r st hm (BitString.length_of_mem_support_uniformList hr) h]

end Foundations.SAEPChallengeCoupling
