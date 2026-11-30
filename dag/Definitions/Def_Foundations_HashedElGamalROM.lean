import Definitions.Def_Foundations_HybridROMExtraction
import Definitions.Def_Foundations_CDHMasked
/-! # Hashed ElGamal query extraction (Boneh–Shoup Theorem 11.4)
The hash coordinate is the canonical pair (v,DH(u,v)). The ordinary-ROM
guessing algorithm receives only u and v. It parses the second field of
a fixed public query and need not decide a Diffie–Hellman relation. -/
namespace Foundations.HashedElGamalROM
open SigabaNeo Cslib ROM HybridROMCPA HybridROMExtraction
variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]
variable (e : ZMod q ≃ₗ[ZMod q] G) (enc : G ↪ Word)
noncomputable def inputs : PMF (G×G) := (Probability.PMF.uniformOfFintype (ZMod q)).bind fun a =>
  (Probability.PMF.uniformOfFintype (ZMod q)).map fun b => (e a,e b)

def encaps (s : G×G) : Instance :=
  ⟨enc s.1,enc s.2,encodeTuple [enc s.2,enc (CDHMasked.dh e s.1 s.2)]⟩
noncomputable def source := (inputs e).map (encaps e enc)

noncomputable def logs (h : ROM.Params) (p : PKE.Params) (E : DEM) (A : Machine 2)
    (b : Bool) (u v : G) : PMF (List Word) :=
  (uniformWord h.outLen).bind fun k => (play h p E b A ⟨enc u,enc v,[]⟩ k empty).map fun z => z.2.2.publicLog

noncomputable def solver (h : ROM.Params) (p : PKE.Params) (E : DEM) (A : Machine 2)
    (b : Bool) (j : ℕ) (u v : G) :=
  (logs enc h p E A b u v).map fun l => (decodeTuple 2 (l.getD j [])).getD 1 []
noncomputable def success (B : G → G → PMF Word) :=
  prob ((inputs e).bind fun s => (B s.1 s.2).map (s,·)) fun z => z.2=enc (CDHMasked.dh e z.1.1 z.1.2)

theorem coordinate (h : ROM.Params) (p : PKE.Params) (E : DEM) (A : Machine 2)
    (b : Bool) (j : ℕ) :
    selected (joint h p (source e enc) E b A) j ≤ success e enc (solver enc h p E A b j) := by
  let μ := (inputs e).bind fun s => (uniformWord h.outLen).bind fun k =>
    (play h p E b A ⟨enc s.1,enc s.2,[]⟩ k empty).map (s,·)
  let l := fun (z : (G×G) × Word × Bool × ROM.State) => z.2.2.2.publicLog.getD j []
  have lhs : selected (joint h p (source e enc) E b A) j =
      prob μ (fun z => l z=(encaps e enc z.1).secret) := by
    unfold selected joint trial source prob
    simp only [μ,PMF.bind_map,PMF.bind_bind,Function.comp_def,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_map_apply]
    rfl
  have rhs : success e enc (solver enc h p E A b j) =
      prob μ (fun z => (decodeTuple 2 (l z)).getD 1 []=enc (CDHMasked.dh e z.1.1 z.1.2)) := by
    unfold success solver logs prob
    simp only [μ,PMF.map_bind,PMF.map_comp,Function.comp_def,PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_map_apply]
    rfl
  rw [lhs,rhs]
  apply ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
  apply PMF.toOuterMeasure_mono
  intro z hz
  obtain ⟨he,_⟩ := hz
  change l z=encodeTuple [enc z.1.2,enc (CDHMasked.dh e z.1.1 z.1.2)] at he
  change (decodeTuple 2 (l z)).getD 1 []=_
  rw [he,show decodeTuple 2 (encodeTuple [enc z.1.2,enc (CDHMasked.dh e z.1.1 z.1.2)])=_ from
      decodeTuple_encodeTuple [enc z.1.2,enc (CDHMasked.dh e z.1.1 z.1.2)]]
  rfl

theorem bound (h : ROM.Params) (p : PKE.Params) (E : DEM) (A : Machine 2) (Q : ℕ)
    (valid : ∀ s,(encaps e enc s).secret.length≤h.maxInput)
    (cap : ∀ b z,z∈(joint h p (source e enc) E b A).support → z.2.2.2.publicLog.length≤Q) :
    ∃ b j,j≤Q ∧ advantage h p (source e enc) E A true ≤ advantage h p (source e enc) E A false +
      2*Q*success e enc (solver enc h p E A b j) := by
  let μ := source e enc
  have s := challenge_gap h p μ (by intro a ha
                                    obtain ⟨i,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
                                    exact valid i) E A
  let b := decide (hit h p μ E false A ≤ hit h p μ E true A)
  have hb : max (hit h p μ E true A) (hit h p μ E false A) = hit h p μ E b A := by
    by_cases hh : hit h p μ E false A ≤ hit h p μ E true A
    · simp [b, hh, max_eq_left hh]
    · simp [b, hh, max_eq_right (le_of_not_ge hh)]
  obtain ⟨j,hj,hp⟩ := pick _ Q (cap b)
  refine ⟨b,j,hj,?_⟩
  rw [hb] at s
  have hh : hit h p μ E b A ≤ Q*success e enc (solver enc h p E A b j) :=
    hp.trans (mul_le_mul_of_nonneg_left (coordinate ..) (Nat.cast_nonneg Q))
  exact s.trans (by rw [mul_assoc]; gcongr <;> linarith)

end Foundations.HashedElGamalROM
