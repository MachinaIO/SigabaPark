import Definitions.Def_Foundations_GaloisVerifierKey

/-! Verify a modified ciphertext under a nonce in an adaptive GCM transcript.
The verifier can reconstruct the required prefix shift from the public old
tag and the private hash key without any extra read of the nonce mask. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisUsedVerification
open SigabaNeo Cslib Probability.PMF GaloisLengths GaloisPolynomial GaloisConcreteField GaloisBlockQueries
open GaloisHashedIV GaloisPrefixBound GaloisVariableTranscript GaloisLaneSecurity GaloisLaneCoupling
open GaloisLaneRisk GaloisShortLane GaloisVerifierKey
open GaloisNonceIntegrity (hash)
abbrev Try (t : ℕ) := NonceBytes × Input × BitString t
noncomputable def extend (t u : ℕ) (hw : t+u=128) (a : BitString t) : R :=
  bits.symm ((coordinates t u hw).symm (a,0))
theorem prefix_ext (t u : ℕ) (hw : t+u=128) (a : BitString t) : tagPrefix t u hw (extend t u hw a)=a := by simp [tagPrefix,extend]
theorem shift (t u : ℕ) (hw : t+u=128) (a b m : R) :
    tagPrefix t u hw (b+(extend t u hw (tagPrefix t u hw (a+m))-a))=tagPrefix t u hw (b+m) := by
  funext i
  have eq := congrFun (prefix_ext t u hw (tagPrefix t u hw (a+m))) i
  simp only [first_bit,map_add,Pi.add_apply] at eq
  simp only [first_bit,map_add,map_sub,Pi.add_apply,Pi.sub_apply,eq]
  abel

noncomputable def trial (t u : ℕ) (hw : t+u=128) (B : ℕ) (h : R) (l : History t) (z : Try t) : Prop :=
  match l.lookup z.1 with
  | none => False
  | some (old,a) => old≠z.2.1 ∧ max (blocks old) (blocks z.2.1)≤B ∧
      tagPrefix t u hw (hash h z.2.1+(extend t u hw a-hash h old))=z.2.2

theorem point (t u : ℕ) (hw : t+u=128) (B : ℕ) (l : History t) (z : Try t) :
    prob (uniformOfFintype R) (fun h => trial t u hw B h l z) ≤ ((B+1:ℕ):ℝ)/2^t := by
  cases e : l.lookup z.1 with
  | none => simp [trial,e,prob];positivity
  | some a =>
    obtain ⟨old,a⟩ := a
    by_cases good : old≠z.2.1 ∧ max (blocks old) (blocks z.2.1)≤B
    · simp only [trial,e,ne_eq,good.1,good.2,not_false_eq_true,true_and]
      apply (altered t u hw old z.2.1 good.1 (extend t u hw a) z.2.2).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.add_le_add_right good.2 1
    · have empty : {h | trial t u hw B h l z}=∅ := by
        ext h;simp only [Set.mem_setOf_eq,trial,e,Set.mem_empty_iff_false,iff_false]
        exact fun ⟨a,b,_⟩ => good ⟨a,b⟩
      simp [prob,empty];positivity

theorem table {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (send : History t → Try t) (Q B M : ℕ)
    (admit : ∀ l∈(full ask (ideal t u hw) Q []).support,
      (names l).Nodup ∧ (∀ v∈names l,ValidMixed B v) ∧ l.length≤Q) :
    prob (sampled u hw ask Q) (fun z => trial t u hw M z.1 z.2.1 (send z.2.1)) ≤
      ((Q+1).choose 2:ℝ)*rate B+((M+1:ℕ):ℝ)/2^t := by
  have gap := compare u hw ask Q B admit (fun h l => trial t u hw M h l (send l))
  have idealBound : prob (deferred u hw ask Q) (fun z => trial t u hw M z.1 z.2.1 (send z.2.1)) ≤ ((M+1:ℕ):ℝ)/2^t := by
    unfold deferred
    simp only [← PMF.bind_pure_comp]
    rw [PMF.bind_comm]
    apply GaloisMaskGame.bind_bound _ _ _ _ (by positivity)
    intro l
    change prob ((uniformOfFintype R).map (fun h => (h,mark h l))) _ ≤ _
    unfold prob
    rw [PMF.toOuterMeasure_map_apply]
    exact point t u hw M l (send l)
  linarith [le_abs_self (prob (sampled u hw ask Q) (fun z => trial t u hw M z.1 z.2.1 (send z.2.1))-
    prob (deferred u hw ask Q) (fun z => trial t u hw M z.1 z.2.1 (send z.2.1)))]

noncomputable def actualTag (t u : ℕ) (hw : t+u=128) (g : Bits → Bits) (v : NonceBytes) (x : Input) :=
  let h := bits.symm (g zeroBits)
  tagPrefix t u hw (hash h x+bits.symm (g (initial h v)))
def Authentic (t u : ℕ) (hw : t+u=128) (g : Bits → Bits) (l : History t) :=
  ∀ row∈l,row.2.2=actualTag t u hw g row.1 row.2.1

theorem records {t L : ℕ} (u : ℕ) (hw : t+u=128) (ask : Policy t L) (g : Bits → Bits)
    (q : ℕ) (l : History t) (ok : Authentic t u hw g l) :
    ∀ r∈(full ask (actual t u hw g) q l).support,Authentic t u hw g r := by
  induction q generalizing l with
  | zero => simpa only [full,PMF.mem_support_pure_iff,forall_eq] using ok
  | succ q ih =>
    intro r hr
    obtain ⟨⟨v,p⟩,_,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
    simp only [actual,PMF.pure_bind] at hr
    apply ih _ _ r hr
    intro row hr
    rcases List.mem_cons.mp hr with eq | mem
    · subst row;rfl
    · exact ok _ mem

theorem validation (t u : ℕ) (hw : t+u=128) (M : ℕ) (g : Bits → Bits) (l : History t) (z : Try t)
    (ok : Authentic t u hw g l) :
    trial t u hw M (bits.symm (g zeroBits)) l z ↔
      ∃ old a,l.lookup z.1=some (old,a) ∧ old≠z.2.1 ∧ max (blocks old) (blocks z.2.1)≤M ∧ actualTag t u hw g z.1 z.2.1=z.2.2 := by
  cases e : l.lookup z.1 with
  | none => simp [e,trial]
  | some a =>
    obtain ⟨old,a⟩ := a
    have mem {v : NonceBytes} {r : Input × BitString t} (s : History t) : s.lookup v=some r → (v,r)∈s := by
      induction s with
      | nil => simp
      | cons a s ih =>
        obtain ⟨x,y⟩ := a
        by_cases eq : v=x
        · subst x; simp [List.lookup_cons]; rintro rfl; simp
        · simpa [List.lookup_cons,beq_eq_false_iff_ne.mpr eq,eq] using ih
    have present := mem l e
    have eq := ok _ present
    change a=actualTag t u hw g z.1 old at eq
    simp only [trial,e,Option.some.injEq,Prod.mk.injEq] 
    subst a
    simp [actualTag,shift]
end Foundations.GaloisUsedVerification
