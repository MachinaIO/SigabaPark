import Definitions.Def_Foundations_AKEOnlineNonce

/-! # Adaptive prequeries against AKE3 and AKE4 ciphertext challenges
The point-mass requirement of Section 21.4.1 holds for every chosen public
key and plaintext and excludes the error ciphertext. The monitor records
ciphertexts inside earlier HSM signing inputs and successful prior encryption
challenges. An arbitrary clocked scheduler hits one of those values at most
choose(T,2) times the point-mass bound in probability.
-/
namespace Foundations.AKEHSMPrequery
open SigabaNeo Cslib AKEPartner AKEWireCheck

def Strong (p : PKE.Params) (I : Impl PKE.sig) (error : W) (ε : ENNReal) :=
  ∀ pk m c,c≠error → PKE.enc p I pk m c≤ε

def signWord (four second : Bool) (pk c peer : W) :=
  let tag := unary (if second then 2 else 1)
  if four then encodeTuple [tag,pk,c] else encodeTuple [tag,pk,c,peer]

def predicted (four : Bool) (wire : W) : Option W := do
  let some (tag::_::c::_) := fields (if four then 3 else 4) wire | none
  if tag=unary 1 ∨ tag=unary 2 then some c else none

theorem bound_word (four second : Bool) (pk c peer : W) :
    predicted four (signWord four second pk c peer)=some c := by
  have parse (xs : List W) : fields xs.length (encodeTuple xs)=some xs := AKEOnlineDriver.parse _
  cases four <;> cases second <;> simp only [predicted,signWord,Bool.false_eq_true,ite_false,ite_true]
  all_goals first
    | rw [show fields 3 (encodeTuple _)=_ from parse [_,_,_]];simp
    | rw [show fields 4 (encodeTuple _)=_ from parse [_,_,_,_]];simp

inductive Action where
  | ordinary
  | sign (wire : W)
  | encrypt (pk : W) (plaintext : PMF W)

structure Monitor (S : Type) where
  state : S
  seen : Finset W := ∅
  bad : Bool := false

variable {S : Type} {ports : ℕ}
abbrev Query (ports : ℕ) := Fin ports × W

noncomputable def oracle (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W)
    (plan : Query ports → S → Action)
    (reply : Query ports → Option W → S → PMF (W × S)) (q : Query ports) (s : Monitor S) : PMF (W × Monitor S) :=
  let go (value : Option W) (seen : Finset W) (bad : Bool) :=
    (reply q value s.state).map fun r => (r.1,⟨r.2,seen,bad⟩)
  match plan q s.state with
  | .ordinary => go none s.seen s.bad
  | .sign w => go none ((predicted four w).elim s.seen (fun c => insert c s.seen)) s.bad
  | .encrypt pk D => D.bind fun m => (PKE.enc p I pk m).bind fun c =>
      go (some c) (insert c s.seen) (s.bad || decide (c≠error ∧ c∈s.seen))

private theorem mass (p : PKE.Params) (I : Impl PKE.sig) (error : W) (ε : ENNReal)
    (strong : Strong p I error ε) (pk m : W) (s : Finset W) :
    (PKE.enc p I pk m).toOuterMeasure {c | c≠error ∧ c∈s} ≤ s.card*ε := by
  classical
  let D := PKE.enc p I pk m
  have cover : {c | c≠error ∧ c∈s} ⊆ ⋃ c∈s.erase error,({c}:Set W) := by
    intro c h
    exact Set.mem_iUnion.mpr ⟨c,Set.mem_iUnion.mpr ⟨Finset.mem_erase.mpr h,rfl⟩⟩
  calc
    _ ≤ D.toOuterMeasure (⋃ c∈s.erase error,({c}:Set W)) := D.toOuterMeasure.mono cover
    _ ≤ ∑ c∈s.erase error,D.toOuterMeasure {c} := MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _c∈s.erase error,ε := Finset.sum_le_sum (fun c hc => by
      rw [PMF.toOuterMeasure_apply_singleton]; exact strong pk m c (Finset.mem_erase.mp hc).1)
    _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul];gcongr;exact Finset.erase_subset ..

theorem risk (p : PKE.Params) (I : Impl PKE.sig) (four : Bool) (error : W) (ε : ENNReal)
    (strong : Strong p I error ε) (plan : Query ports → S → Action)
    (reply : Query ports → Option W → S → PMF (W × S)) (A : Machine ports) (input : W) (s : S) :
    (A.runWith (oracle p I four error plan reply) input ({state:=s} : Monitor S)).toOuterMeasure
      {r | r.2.bad=true} ≤ (A.time.choose 2 : ℕ)*ε := by
  classical
  let m : Monitor S := {state:=s}
  suffices H : (A.runWith (oracle p I four error plan reply) input m).toOuterMeasure {r | r.2.bad=true}≤
      ((A.time*m.seen.card+A.time.choose 2 : ℕ):ENNReal)*ε by simpa [m] using H
  apply ProbOracleComp.toOuterMeasure_bad_choose_two_le (handler:=oracle p I four error plan reply)
    (bad:=fun x => x.bad=true) (fun x => x.seen.card) ε _ _ (A.machine.query_bounds_runOracle A.time input).1 (s:=m) (by simp [m])
  · intro q z clean
    cases a : plan q z.state with
    | ordinary | sign => simp [oracle,a,PMF.toOuterMeasure_map_apply,Set.preimage,clean]
    | encrypt pk D =>
      simp only [oracle,a]
      rw [PMF.toOuterMeasure_bind_apply]
      calc
        _ ≤ ∑' k,D k*(z.seen.card*ε) := by
          apply tsum_le_tsum; intro k
          apply mul_le_mul_right
          rw [PMF.toOuterMeasure_bind_apply]
          convert mass p I error ε strong pk k z.seen using 1
          rw [PMF.toOuterMeasure_apply]
          apply tsum_congr;intro c
          by_cases h : c≠error ∧ c∈z.seen <;> simp [PMF.toOuterMeasure_map_apply,Set.preimage,clean,h,Set.indicator,(PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr (Set.subset_univ _)]
        _ = _ := by rw [ENNReal.tsum_mul_right,D.tsum_coe,one_mul]
  · intro q z _ r hr _
    cases a : plan q z.state with
    | ordinary =>
      simp only [oracle,a,PMF.mem_support_map_iff] at hr
      obtain ⟨_,_,rfl⟩ := hr
      exact Nat.le_succ _
    | sign w =>
      simp only [oracle,a,PMF.mem_support_map_iff] at hr
      obtain ⟨_,_,rfl⟩ := hr
      cases predicted four w with
      | none => exact Nat.le_succ _
      | some c => exact Finset.card_insert_le ..
    | encrypt pk D =>
      simp only [oracle,a,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
      obtain ⟨_,_,_,_,_,_,rfl⟩ := hr
      exact Finset.card_insert_le ..

end Foundations.AKEHSMPrequery
