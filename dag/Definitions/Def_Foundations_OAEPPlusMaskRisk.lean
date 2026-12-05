import Definitions.Def_Foundations_OAEPMaskRisk

/-! # Adaptive OAEP+ programming cost for all three masks
Projecting old addresses onto the initial seed bits covers the first two
ports with one cache bound. The masked message and checksum form a fresh
uniform address for the third port, independent of the prior table. -/
namespace Foundations.OAEPPlusMaskRisk
open SigabaNeo Cslib Cslib.Probability Cslib.Interactive ROM OAEPPlusROM
open scoped ENNReal

private theorem projectRisk {α β : Type} (μ : PMF α) (n : ℕ) (proj : α → Word)
    (law : μ.map proj=uniformWord n) (st : ROM.State) (read : Word → Word)
    (f g : α → PMF β) (agree : ∀ a∈μ.support,
      (∀ key,read key=proj a → st.table.lookup key=none) → f a=g a) :
    CloseTo (μ.bind f) (μ.bind g) ((st.table.length:ℝ≥0∞)*(1/2^n)) := by
  let keys := (st.table.map (fun v => read v.1)).toFinset
  apply (CloseTo.bind_of_eq_on μ f g (proj ⁻¹' (keys : Set Word)) ?_).mono
  · rw [←PMF.toOuterMeasure_map_apply,law]
    apply (BitString.toOuterMeasure_uniformList_finset_le ..).trans
    have hc : keys.card≤st.table.length := (List.toFinset_card_le _).trans_eq (List.length_map ..)
    gcongr
  · intro a ha fresh
    apply agree a ha
    intro key eq
    have absent : key∉st.table.map Prod.fst := by
      intro hk;obtain ⟨kv,hkv,e⟩ := List.mem_map.mp hk
      exact fresh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨kv,hkv,by rw [e,eq]⟩))
    generalize st.table=xs at absent ⊢
    induction xs with
    | nil => rfl
    | cons kv xs ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at absent
      rw [List.lookup_cons,beq_false_of_ne absent.1];exact ih absent.2

noncomputable def coins (w : Widths) : PMF (Word × Word) :=
  let raw := uniformWord (params w).outLen
  raw.bind fun g => raw.map (g,·)

def left (w : Widths) (m : Word) (gt : Word × Word) :=
  OTP.xorWord m (gt.1.take w.msg)++gt.2.take w.tag

theorem left_uniform (w : Widths) (m : Word) (hm : m.length=w.msg) :
    (coins w).map (left w m)=uniformWord (w.msg+w.tag) := by
  let raw := uniformWord (params w).outLen
  have tag : raw.map (List.take w.tag)=uniformWord w.tag :=
    BitString.uniformList_take (by simp [params] <;> omega)
  have cut : raw.map (List.take w.msg)=uniformWord w.msg :=
    BitString.uniformList_take (by simp [params] <;> omega)
  have mask : raw.map (fun g => OTP.xorWord m (g.take w.msg))=uniformWord w.msg := by
    rw [←OAEPFreshChallenge.shift w.msg m hm,←cut,PMF.map_comp];rfl
  change _=BitString.uniformList (w.msg+w.tag)
  rw [BitString.uniformList_add]
  change _=(uniformWord w.msg).bind fun x => (uniformWord w.tag).map (x++·)
  rw [←mask,←tag]
  simp [coins,left,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def,raw]

noncomputable def rest {α : Type} (forced : Bool) (w : Widths) (m r : Word)
    (st : ROM.State) (next : Word × ROM.State → PMF α) (gt : Word × Word) :=
  let s := left w m gt
  let st' := OAEPPlusFreshChallenge.put false true (r++m) gt.2
    (OAEPPlusFreshChallenge.put false false r gt.1 st)
  let port := if forced then OAEPMaskRisk.write (params w) true w.seed (false::s) st'
    else call w true false w.seed s st'
  port.bind fun b => next (s++OTP.xorWord r b.1,b.2)

theorem adaptive {α : Type} (w : Widths) (m : Word) (st : ROM.State) (hm : m.length=w.msg)
    (next : Word × ROM.State → PMF α) :
    CloseTo ((uniformWord w.seed).bind fun r => (pad w m r st).bind next)
      ((uniformWord w.seed).bind fun r => (coins w).bind (rest true w m r st next))
      ((st.table.length:ℝ≥0∞)*(1/2^w.seed)+(st.table.length:ℝ≥0∞)*(1/2^(w.msg+w.tag))) := by
  let mid := fun r => (coins w).bind (rest false w m r st next)
  apply CloseTo.trans (ν := (uniformWord w.seed).bind mid)
  · apply projectRisk _ w.seed id (PMF.map_id _) st (fun key => (key.drop 2).take w.seed)
    intro r hr old
    have size := BitString.length_of_mem_support_uniformList hr
    have one := OAEPPlusFreshChallenge.assign w false false w.msg r st
      (by simp [params,size];omega) (old _ (by simp [size]))
    have oldTag := old (false::true::(r++m)) (by simp [←size])
    have two (g : Word) := OAEPPlusFreshChallenge.assign w false true w.tag (r++m)
      (OAEPPlusFreshChallenge.put false false r g st)
      (by simp [params,hm,size];omega) (by
        simpa [OAEPPlusFreshChallenge.put,record,program,List.lookup] using oldTag)
    change (((call _ false false w.msg r st).bind fun g =>
      (call _ false true w.tag (r++m) g.2).bind fun t =>
      (call _ true false w.seed (OTP.xorWord m g.1++t.1) t.2).bind fun b =>
      PMF.pure ((OTP.xorWord m g.1++t.1)++OTP.xorWord r b.1,b.2)).bind next)=_
    simp [one,PMF.bind_map,Function.comp_def,two,PMF.bind_bind,mid,coins,rest,left]
  · apply CloseTo.bind_right
    intro r _
    apply projectRisk _ (w.msg+w.tag) (left w m) (left_uniform _ _ hm) st (List.drop 2)
    intro gt hgt old
    have rawlen : gt.2.length=(params w).outLen := by
      obtain ⟨g,_,ht⟩ := (PMF.mem_support_bind_iff ..).mp hgt
      obtain ⟨t,ht',rfl⟩ := (PMF.mem_support_map_iff ..).mp ht
      exact BitString.length_of_mem_support_uniformList ht'
    let s := left w m gt
    have miss := old (true::false::s) (by simp [s])
    let st' := OAEPPlusFreshChallenge.put false true (r++m) gt.2
      (OAEPPlusFreshChallenge.put false false r gt.1 st)
    have eq := OAEPMaskRisk.fresh_eq (params w) true w.seed (false::s) st'
      (by simp [s,left,hm,params,rawlen];omega) (by
        simpa [st',OAEPPlusFreshChallenge.put,record,program,List.lookup] using miss)
    change ((OAEPMaskingROM.call _ true w.seed (false::s) st').bind _)=_
    rw [eq];rfl

end Foundations.OAEPPlusMaskRisk
