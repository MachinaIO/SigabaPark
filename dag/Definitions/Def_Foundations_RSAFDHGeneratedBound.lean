import Definitions.Def_Foundations_RSAFDHReplayProbability
import Definitions.Def_Foundations_CramerShoup_Kit

/-! # RSA-FDH finite inversion bound for the genuine adaptive ROM game
At a fixed modulus, the finite RSA reduction bounds the original
generated-key signature game after all auxiliary ROM addresses, supported
keys and private coins have been averaged out. -/
namespace Foundations.RSAFDHGeneratedBound
open Classical SigabaNeo Cslib ROM FDHAdaptiveTableSplit FDHWholeOracle RSAFDHAdaptiveAddresses
open FDHGeneratedKeyGame FDHSignatureExperiment RSAFDHMachineGame RSAFDHWordDriver
open RSARevealBounded RSARevealExperiment FDHMachineStrategy
variable {n : ℕ} [NeZero n]

theorem average {α : Type} (μ : PMF α) (K : α → PMF Bool) (B : ℝ)
    (bound : ∀ x∈μ.support,prob (K x) (·=true)≤B) : prob (μ.bind K) (·=true)≤B := by
  have diff := CSKit.abs_outer_bind_sub_le μ K (fun _ => PMF.pure false) ({true} : Set Bool) (ε:=B)
  have base (d : PMF Bool) : (d.toOuterMeasure {true}).toReal=prob d (·=true) := by
    unfold prob;congr 2
  simp only [PMF.bind_const] at diff
  have zero : ((PMF.pure false).toOuterMeasure {true}).toReal=0 := by simp [PMF.toOuterMeasure_pure_apply]
  simp only [zero,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg,base] at diff
  apply (le_abs_self _).trans
  apply diff
  intro x hx
  rw [abs_of_nonneg (show 0≤prob (K x) (·=true) from ENNReal.toReal_nonneg)]
  exact bound x hx

theorem bound (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation) (A : Machine 2)
    (m L e : ℕ) (room : m≤h.maxInput) (lens : p.msgLens={m})
    (epos : 0<e) (hb : 2^h.outLen<n) (perm : Function.Bijective (fun x : ZMod n => x^e))
    (kg : PMF (Word × Word)) (gen : ∀ f,eval h f (keys i p)=kg)
    (localLaws : ∀ (inside : (a : {a : Row (h:=h) // atWidth m a}) → Cell (h:=h))
      (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) (k : Word × Word),k∈kg.support →
      let f := merge (atWidth m) inside outside
      let ys := fun j => inside (slice m room j)
      let roots := ((RSAFDHRangeROM.table h.outLen e hb perm).symm ys).val
      let c := plain (n:=n) m h.outLen L (spare m outside)
      (∀ x j,c.message x=some j → eval h f (first i Signature.Alg.sign p [k.2,x])=PMF.pure (c.signature (roots j))) ∧
      ∀ x s,eval h f (first i Signature.Alg.verify p [k.1,x,s])=PMF.pure (encBit
        (FDHAdaptiveReplay.verify c.message (residue L) (fun j (z : ZMod n) =>
          decide (z^e=((RSAFDHRangeROM.rank h.outLen hb).symm (BitString.equivFin h.outLen (ys j))).val)) x s)))
    (P Q T : ℕ) (hp : P.Prime) (hq : Q.Prime) (hne : P≠Q) (hn : n=P*Q)
    (he : e.Coprime ((P-1)*(Q-1))) (width : n≤4*2^h.outLen) (δ : ℝ)
    (inversionBound : ∀ (outside : (a : {a : Row (h:=h) // ¬atWidth m a}) → Cell (h:=h)) k,
      k∈kg.support → ∀ coins,coins∈(uniformWord A.time).support →
      let S := strategy (plain (n:=n) m h.outLen L (spare m outside)) A
        (encodeTuple [Signature.paramsWord p,k.1]) coins
      (∑ y : ZMod n,finiteSingle A.time e (2^h.outLen) T hb (driver h.outLen hb S) (A.time+1) y)/n ≤ δ) :
    prob (ROMSignature.forgeExp h p i none A) (Signature.Wins p) ≤
      2.72*(A.time+1)*(δ + Fintype.card (Msg m)*(3/4:ℝ)^T) := by
  let μ := ROMSignature.forgeExp h p i none A
  have indicator : prob μ (Signature.Wins p)=prob (μ.map (fun z => decide (Signature.Wins p z))) (·=true) := by
    unfold prob;rw [PMF.toOuterMeasure_map_apply];congr 2;ext z;simp
  rw [indicator,RSAFDHGeneratedForgery.game h p i A m L e room lens epos hb perm kg gen localLaws]
  apply average
  intro outside _
  apply average
  intro k hk
  apply average
  intro coins hc
  have r := RSAFDHReplayProbability.bound m h.outLen L P Q e T hp hq hne hn he epos hb width perm
    (spare m outside) A (encodeTuple [Signature.paramsWord p,k.1]) coins
  exact r.trans (mul_le_mul_of_nonneg_left (add_le_add_left (inversionBound outside k hk coins hc) _) (by positivity))
end Foundations.RSAFDHGeneratedBound
