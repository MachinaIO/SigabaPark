import Definitions.Def_Foundations_GaloisBlockIntegrity
import Definitions.Def_Foundations_GaloisShortForgery

/-! Section 9.7. A single real block-cipher observer checks the transmitted
prefix. Suffix enumeration applies only to its uniform-table law, leaving
the PRP gap and switching charge unscaled. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisShortBlock
open Cslib SigabaNeo Probability.PMF GaloisPolynomial GaloisConcreteField GaloisConcreteEncoding
open GaloisBlockQueries GaloisLengths GaloisCounter GaloisNonceTranscript GaloisPrefixBound
open GaloisPRFObserver GaloisAdaptiveDomains

abbrev Outcome (t : ℕ) := Bool × R × BitString t
abbrev Send (t : ℕ) := Log R → ProbComp (GaloisShortForgery.Attempt t)

noncomputable def complete (t u : ℕ) (hw : t+u=128) (a : BitString t) (s : BitString u) :=
  bits.symm ((coordinates t u hw).symm (a,s))
noncomputable def eligible (B : ℕ) (l : Log R) (n : Nonce) (x : Input) : Bool := by
  classical exact decide (blocks x≤B ∧ (l.lookup n).elim True (fun old => blocks old.1≤B ∧ old.1≠x))
noncomputable def close {t : ℕ} (B : ℕ) (l : Log R) (z : GaloisShortForgery.Attempt t) : Pgm (Outcome t) :=
  collect bits.symm.toEquiv [reserved,mask z.1] (fun f =>
    (eligible B l z.1 z.2.1,auth block lengthBlock.toEmbedding f z.1 z.2.1,z.2.2)) (fun _ => 0)

noncomputable def raw {L t : ℕ} (B : ℕ) (ask : Ask L) (send : Send t) : ℕ → Log R → Program (Outcome t)
  | 0,l => do let z ← ProbOracleComp.sample (send l); lift (close B l z)
  | q+1,l => do
    let z ← ProbOracleComp.sample (ask l)
    if (l.lookup z.1).isSome then raw B ask send q l else do
      let (r,_) ← lift (operation block lengthBlock.toEmbedding bits.symm.toEquiv z.1 z.2.val.val)
      raw B ask send q ((z.1,r)::l)

noncomputable def shortTest (t u : ℕ) (hw : t+u=128) (o : Outcome t) :=
  o.1 && decide (tagPrefix t u hw o.2.1=o.2.2)
noncomputable def fullTest (t u : ℕ) (hw : t+u=128) (s : BitString u) (o : Outcome t) :=
  o.1 && decide (o.2.1=complete t u hw o.2.2 s)
noncomputable def sendFull (t u : ℕ) (hw : t+u=128) (s : BitString u) (send : Send t) : Submit :=
  fun l => do let z ← send l; return (z.1,z.2.1,complete t u hw z.2.2 s)

theorem quota {L t : ℕ} (B Q : ℕ) (ask : Ask L) (send : Send t) (l : Log R) :
    (raw B ask send Q l).IsQueryBounded (Q*(L+2)+2) := by
  induction Q generalizing l with
  | zero =>
    simp only [raw,Nat.zero_mul,Nat.zero_add]
    refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=2) (fun z => ?_)
    exact (calls_le _ [reserved,mask z.1] _ _).probOracleComp
  | succ Q ih =>
    simp only [raw]
    conv_rhs => rw [← Nat.zero_add ((Q+1)*(L+2)+2)]
    refine OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.sample _) (m:=(Q+1)*(L+2)+2) (fun z => ?_)
    split
    · exact (ih l).mono (by simp [Nat.succ_mul])
    · apply (((correct block lengthBlock.toEmbedding bits.symm.toEquiv z.1 z.2.val.val id).1.probOracleComp).bind
          (fun r => ih ((z.1,r.1)::l))).mono
      have := z.2.property
      rw [Nat.succ_mul]; omega

theorem completed {L : ℕ} (t u : ℕ) (hw : t+u=128) (s : BitString u) (B Q : ℕ) (ask : Ask L)
    (send : Send t) (l : Log R) (g : Bits → Bits) :
    (run g (raw B ask send Q l)).map (fullTest t u hw s) =
      run g (observer B ask (sendFull t u hw s send) Q l) := by
  classical
  induction Q generalizing l with
  | zero =>
    simp only [raw,observer,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,
      monad_bind_eq_bind,sendFull,ProbComp.eval_bind,ProbComp.eval_pure,PMF.bind_bind,PMF.pure_bind,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext z
    simp only [OracleComp.interpret_pure,monad_pure_eq_pure,PMF.pure_bind]
    change (run g (lift (close B l z))).map _ = run g (lift _)
    rw [lift_law,lift_law,PMF.pure_map,final_law]
    apply congrArg PMF.pure
    simp [close,collect_eq,install,fullTest,eligible,check,auth,GaloisSingleTable.typed,Function.comp_def]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hb,hl⟩,he⟩
      exact decide_eq_true ⟨hb,he,hl⟩
    · intro h
      obtain ⟨hb,he,hl⟩ := of_decide_eq_true h
      exact ⟨⟨hb,hl⟩,he⟩
  | succ q ih =>
    simp only [raw,observer,run,OracleComp.interpret_bind,ProbOracleComp.interpret_sample,monad_bind_eq_bind,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext z
    split
    · apply ih
    · simp only [OracleComp.interpret_bind,monad_bind_eq_bind,PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun r => ih ((z.1,r.1)::l))

theorem random {L : ℕ} (t u : ℕ) (hw : t+u=128) (B Q : ℕ) (ask : Ask L) (send : Send t) :
    let U := uniformOfFintype (Bits → Bits)
    prob (U.bind fun g => run g (raw B ask send Q [])) (fun z => shortTest t u hw z=true) ≤
      ((B+1:ℕ):ℝ)/2^t := by
  intro U
  let μ := U.bind fun g => run g (raw B ask send Q [])
  have each (s : BitString u) : prob μ (fun o => fullTest t u hw s o=true) ≤ ((B+1:ℕ):ℝ)/2^128 := by
    have eq : μ.map (fullTest t u hw s) = realGame U B Q ask (sendFull t u hw s send) := by
      simp only [μ,PMF.map_bind,completed,realGame,run_law,GaloisSingleTable.play]
    have he := GaloisSingleTable.bound B Q (askLaw ask) (fun l => ProbComp.eval (sendFull t u hw s send l))
    change prob (realGame U B Q ask (sendFull t u hw s send)) (·=true) ≤ _ at he
    rw [← eq] at he
    simp only [prob,PMF.toOuterMeasure_map_apply] at he
    exact he
  have hs := union_bound μ _ _ (fun o (h : shortTest t u hw o=true) => by
    obtain ⟨he,hp⟩ := Bool.and_eq_true_iff.mp h
    let e := bits.toEquiv.trans (coordinates t u hw)
    refine ⟨(e o.2.1).2, Bool.and_eq_true_iff.mpr ⟨he,decide_eq_true ?_⟩⟩
    change o.2.1=e.symm _
    apply e.apply_eq_iff_eq.mp
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (of_decide_eq_true hp) rfl) _ (by positivity) each
  rw [BitString.card,Nat.cast_pow,Nat.cast_ofNat] at hs
  apply hs.trans_eq
  rw [← hw,pow_add]
  field_simp

noncomputable def observe {L : ℕ} (t u : ℕ) (hw : t+u=128) (B Q : ℕ) (ask : Ask L) (send : Send t) : Program Bool := do
  let o ← raw B ask send Q []
  return shortTest t u hw o

theorem integrity {L : ℕ} (t u : ℕ) (hw : t+u=128) (B Q : ℕ) (ask : Ask L) (send : Send t)
    (s k : ℕ) (I : Impl BlockCipher.sig) :
    let a := observe t u hw B Q ask send
    let D := GaloisBlockIntegrity.keyed s k I
    let N := Q*(L+2)+2
    a.IsQueryBounded N ∧ prob (D.bind fun g => run g (raw B ask send Q []))
      (fun o => shortTest t u hw o=true) ≤
      |observed D a-observed GaloisBlockIntegrity.permutations a|+(N.choose 2 : ℝ)/2^128+((B+1:ℕ):ℝ)/2^t := by
  intro a D N
  have hq : a.IsQueryBounded N := OracleComp.IsCostBounded.bind (quota B Q ask send []) (m:=0) (fun _ => .pure _ _)
  refine ⟨hq,?_⟩
  have law (d : PMF (Bits → Bits)) : observed d a =
      prob (d.bind fun g => run g (raw B ask send Q [])) (fun o => shortTest t u hw o=true) := by
    unfold observed
    have e : (d.bind fun g => run g a) = (d.bind fun g => run g (raw B ask send Q [])).map (shortTest t u hw) := by
      simp only [a,observe,run,OracleComp.interpret_bind,OracleComp.interpret_pure,monad_bind_eq_bind,
        monad_pure_eq_pure,PMF.map_bind,← PMF.bind_pure_comp,Function.comp_def,PMF.bind_bind]
    rw [e]; simp only [prob,PMF.toOuterMeasure_map_apply]; rfl
  let U := uniformOfFintype (Bits → Bits)
  have hr := random t u hw B Q ask send
  have sw := GaloisBlockIntegrity.switching a N hq
  have d := le_abs_self (observed D a-observed GaloisBlockIntegrity.permutations a)
  have e := le_abs_self (observed GaloisBlockIntegrity.permutations a-observed U a)
  rw [← law D]
  have hi : observed U a ≤ ((B+1:ℕ):ℝ)/2^t := (law U) ▸ hr
  change |observed GaloisBlockIntegrity.permutations a-observed U a|≤_ at sw
  linarith
end Foundations.GaloisShortBlock
