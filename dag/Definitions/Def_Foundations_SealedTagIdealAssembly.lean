import Definitions.Def_Foundations_SealedTagTrials
import Definitions.Def_Foundations_SealedTagFreshSecurity

/-! Theorem 9.3. In the online independent-pad game, assemble fresh-IV and
first-matching-IV trials for variable-length, possibly malformed output.
The public transcript is independent of the MAC key even at early halt. -/
namespace Foundations.SealedTagIdealAssembly
open SigabaNeo Cslib Probability.PMF SealedTagTrials SealedTagOneSignature
open scoped ENNReal

noncomputable def publicOracle (p : MAC.Params) (v t : ℕ) (q : Fin 1 × W) (s : List W) :=
  if MAC.IsMsg p q.2 then (uniformOfFintype (BitString v)).bind fun iv =>
    (uniformWord (q.2.length+t)).map fun u => (encodeTuple [PRF.funWord iv,u],PRF.funWord iv::s)
  else PMF.pure ([],s)

theorem public_step (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (q : Fin 1 × W) (s : List Full) :
    (oracle p I k v n q s).map (fun z => (z.1,z.2.map Full.iv))=publicOracle p v t q (s.map Full.iv) := by
  unfold oracle publicOracle
  split
  next hm =>
    simp only [PMF.map_bind,PMF.map_comp,← PMF.bind_pure_comp,Function.comp_def,List.map_cons]
    rw [PMF.bind_comm]
    rw [← PMF.bind_const (MAC.sign p I k q.2) ((uniformOfFintype (BitString v)).bind _)]
    simp only [PMF.bind_bind,PMF.pure_bind]
    apply bind_congr_on_support
    intro tag ht
    have h := SealedTagHiddenTags.row v n t q.2 tag (width _ hm _ ht) (fits _ hm) []
    have e := congrArg (PMF.map (fun z : W × History => (z.1,z.2.map Row.iv ++ s.map Full.iv))) h
    simpa only [PMF.map_bind,PMF.map_comp,← PMF.bind_pure_comp,Function.comp_def,List.map_cons,
      List.map_nil,List.cons_append,List.nil_append,PMF.bind_bind,PMF.pure_bind,packet,wire,record,Bool.false_eq_true,ite_false] using e
  next => simp

noncomputable def payload (v n t : ℕ) (w : W) (ivs : List W) : Option W :=
  match decodeArgs 2 w with
  | some [iv,u] => if iv.length=v ∧ iv∉ivs ∧ t≤u.length ∧ u.length≤n then some u else none
  | _ => none

noncomputable def fresh (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (w : W) (ivs : List W) : PMF Bool :=
  (payload v n t w ivs).elim (PMF.pure false) (fun u => SealedTagFreshSecurity.fresh p I k (u.length-t) n u)

theorem good_payload (v n t : ℕ) (w : W) (ivs : List W) {u : W} (h : payload v n t w ivs=some u) :
    t≤u.length ∧ u.length≤n := by
  unfold payload at h
  split at h
  next iv u' dec =>
    split at h
    next ok => cases h; exact ok.2.2
    next => contradiction
  next => contradiction

theorem fresh_bound (p : MAC.Params) (I : Impl MAC.sig) (v n t : ℕ)
    (quota : ∀ A : Machine 1, WinBits p.secBits A.cost (prob (EtM.OneTime.forge p I A) (·=true)))
    (w : W) (ivs : List W) :
    WinBits p.secBits (SealedTagFreshMachine.budget p n t)
      (prob ((uniformWord p.keyLen).bind fun k => fresh p I k v n t w ivs) (·=true)) := by
  cases e : payload v n t w ivs with
  | none => simp [fresh,e,WinBits,prob,PMF.bind_const,PMF.toOuterMeasure_pure_apply]
  | some u =>
    obtain ⟨ht,hn⟩ := good_payload _ _ _ _ _ e
    have H := SealedTagFreshSecurity.maximum p I t n quota (PMF.pure (u.length-t,u)) (by
      intro z hz; obtain rfl : z=(u.length-t,u) := by simpa using hz
      dsimp;omega)
    simpa only [fresh,e,Option.elim_some,PMF.pure_bind] using H

noncomputable def ideal (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (A : Machine 1) (w : W) :=
  (A.runWith (oracle p I k v n) w []).bind fun z =>
    if (hit z.1 z.2).isSome then repeated p I k n t z.1 z.2
    else fresh p I k v n t z.1 (z.2.map Full.iv)

theorem exclusive (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ) (w : W) (s : List Full) :
    (if (hit w s).isSome then repeated p I k n t w s else fresh p I k v n t w (s.map Full.iv)) true =
      repeated p I k n t w s true + fresh p I k v n t w (s.map Full.iv) true := by
  cases e : hit w s with
  | none => simp [repeated,e]
  | some r =>
    have no : payload v n t w (s.map Full.iv)=none := by
      unfold hit at e
      split at e
      next iv u dec =>
        have hr := List.mem_reverse.mp (List.mem_of_find?_eq_some e)
        have hi : r.iv=iv := by simpa using List.find?_some e
        have hm : iv∈s.map Full.iv := List.mem_map.mpr ⟨r,hr,hi⟩
        simp [payload,dec,hm]
      next => contradiction
    simp [fresh,no]

theorem independent (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    ideal p I k v n t A w true =
      (∑ j ∈ Finset.range A.time, macTrial p I k v n t j A w true) +
        ((A.runWith (publicOracle p v t) w []).bind fun z => fresh p I k v n t z.1 z.2) true := by
  have h := ProbOracleComp.runWith_map_state (oracle p I k v n) (publicOracle p v t)
    (List.map Full.iv) (public_step p I k v n t fits width) (A.machine.runOracle A.time w) []
  change (A.runWith _ w []).map _ = A.runWith (publicOracle p v t) w [] at h
  rw [← h,PMF.bind_map,← assembly p I k v n t fits width A w]
  simp only [ideal,PMF.bind_apply,Function.comp_def,exclusive,mul_add,ENNReal.tsum_add]

end Foundations.SealedTagIdealAssembly
