import Definitions.Def_Foundations_GQIDPassiveTape
import Definitions.Def_Foundations_GQIDHonest
import Definitions.Def_Foundations_IDRelayGame
import Definitions.Def_Foundations_SigmaReplayCutoff
/-! # Statistical public simulation and eavesdropping security for GQ identification -/
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Foundations.GQIDPassive
open SigabaNeo SigabaNeo.Lattices.Algo Cslib GQTape NumberKit SigmaReplayCutoff GQIDImpl
open scoped ENNReal
private theorem reverse_score {A : Type} {μ ν : PMF A} {δ : ℝ} (dom : Dominated μ ν 1 δ)
    (f : A → ℝ≥0∞) (hf : ∀ a,f a≤1) : mean ν f≤mean μ f+ENNReal.ofReal δ := by
  let g := fun a => 1-f a
  have hg (a) : g a≤1 := tsub_le_self
  have sum (D : PMF A) : mean D f+mean D g=1 := by
    rw [←mean_add,←mean_const D 1]
    congr 1;funext a;exact add_tsub_cancel_of_le (hf a)
  have fin (D : PMF A) (v : A → ℝ≥0∞) (b : ∀ a,v a≤1) : mean D v≠⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((mean_mono D v _ (fun a _ => b a)).trans_eq (mean_const D 1))
  have below := tsum_mul_le_of_dominated dom g hg
  simp only [ENNReal.ofReal_one,one_mul] at below
  change mean μ g≤mean ν g+_ at below
  have br := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨fin ν g hg,ENNReal.ofReal_ne_top⟩) below
  have eq (D : PMF A) := congrArg ENNReal.toReal (sum D)
  rw [←ENNReal.toReal_le_toReal (fin ν f hf) (ENNReal.add_ne_top.mpr ⟨fin μ f hf,ENNReal.ofReal_ne_top⟩)]
  have a := eq μ
  have b := eq ν
  simp only [ENNReal.toReal_add (fin _ _ hf) (fin _ _ hg),ENNReal.toReal_one] at a b
  rw [ENNReal.toReal_add (fin _ _ hg) ENNReal.ofReal_ne_top] at br
  rw [ENNReal.toReal_add (fin _ _ hf) ENNReal.ofReal_ne_top]
  linarith

theorem close (p : ID.Params) (k h l r e s : ℕ) [NeZero (l*r)] (hl : l.Prime) (hr : r.Prime)
    (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r)) (he : e<2^(k+1)) (x : U (l*r)) :
    let w := k+1
    let M := (GQIDPassiveTape.sampler (ID.paramsWord p).length k h (l*r) e s).M
    IDTranscriptError.Close (IDTranscript.transcript p (impl p k h (l*r) e s) (word w (x^e)) (word w x))
      (M.run (encodeTuple [ID.paramsWord p,word w (x^e)])) (2*ENNReal.ofReal ((1/2:ℝ)^s)) := by
  dsimp only
  have hn : 1<l*r := by nlinarith [hl.two_le,hr.two_le]
  rw [transcript p k h (l*r) e s hn hw he x,GQIDPassiveTape.run _ k h (l*r) e s hn hw he]
  intro f hf
  change mean _ f≤mean _ f+_
  rw [mean_bind,mean_bind,←mean_const (uniformWord h) (2*_ : ℝ≥0∞),←mean_add]
  apply mean_mono
  intro c _
  let w := k+1
  let n := l*r
  let ideal := Probability.PMF.uniformOfFintype (U n)
  let H := fun a : U n => view w e x a c
  let S := fun z : U n => encodeTuple [word w (z^e/(x^e)^(val c)),c,word w z]
  have eq : ideal.map S=ideal.map H := by
    have v := PreimageSigma.simulate (PreimageSigma.power (ZMod n)ˣ e) x (val c)
    simpa [ideal,S,H,view,PMF.map_comp,Function.comp_def,PreimageSigma.simPair,PreimageSigma.response,PreimageSigma.power] using congrArg
      (PMF.map (fun a : U n × U n => encodeTuple [word w a.1,c,word w a.2])) v
  have dom := GQSample.sampling_error l r w s hl hr apart hw tight
  have a := tsum_mul_le_of_dominated (RSATDF.dominated_map dom H) f hf
  simp only [ENNReal.ofReal_one,one_mul] at a
  have b := reverse_score (RSATDF.dominated_map dom S) f hf
  change mean (ideal.map S) f≤_ at b
  rw [eq] at b
  change mean ((GQSample.coins w s n).map H) f≤mean ((GQSample.coins w s n).map S) f+2*_
  rw [two_mul,←add_assoc]
  exact a.trans (add_le_add_left b _)
noncomputable def relay (p : ID.Params) (k h n e s : ℕ) (A : Machine 4) :=
  let P := (ID.paramsWord p).length
  let M := (GQIDPassiveTape.sampler P k h n e s).M
  IDRelayTape.wrapper M (SigmaShares.limbs2 P (k+1)) (IDRelayGame.replyLimit (impl p k h n e s) M) A

theorem security (p : ID.Params) (k h l r e s : ℕ) [NeZero (l*r)]
    (hl : l.Prime) (hr : r.Prime) (apart : l≠r) (hw : l*r<2^(k+1)) (tight : 2^(k+1)≤2*(l*r))
    (he : e<2^(k+1)) (hh : 0<h) (hlen : h≤k+1) (hp : e.Prime)
    (cop : (Nat.card (U (l*r))).Coprime e) (A : Machine 4) :
    prob (ID.exp p (impl p k h (l*r) e s) ID.Attack.eavesdropping A) (fun v => v.2.won=true) ≤
      (1/2:ℝ)^s+1/2^h+Real.sqrt (((Probability.PMF.uniformOfFintype (U (l*r))).bind
        (GQThreeChannel.solve p (k+1) h (l*r) e (relay p k h (l*r) e s A))) true).toReal+
        A.time*(2*(1/2:ℝ)^s) := by
  let I := impl p k h (l*r) e s
  let M := (GQIDPassiveTape.sampler (ID.paramsWord p).length k h (l*r) e s).M
  let N := SigmaShares.limbs2 (ID.paramsWord p).length (k+1)
  let δ := 2*ENNReal.ofReal ((1/2:ℝ)^s)
  let E := {v : List Bool × ID.GameState | v.2.won=true}
  have hn : 1<l*r := by nlinarith [hl.two_le,hr.two_le]
  have keys := gen p k h (l*r) e s hn hw he
  have reduce := IDRelayGame.reduction p I M N (by
    intro a ha
    rw [keys,PMF.mem_support_map_iff] at ha
    obtain ⟨x,_,rfl⟩ := ha
    change (encodeTuple [ID.paramsWord p,word (k+1) (x^e)]).length=_
    simp [RSAHashStages.enc_len,RSAHashStages.bytes,SigmaShares.limbs2,N,word];omega) A δ (by
      intro a ha
      rw [keys,PMF.mem_support_map_iff] at ha
      obtain ⟨x,_,rfl⟩ := ha
      exact close p k h l r e s hl hr apart hw tight he x) E
  let D := ID.exp p I ID.Attack.direct (relay p k h (l*r) e s A)
  change _≤D.toOuterMeasure E+A.time*δ at reduce
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top (ElGamal.outer_le_one D E)
  have fd : (A.time:ℝ≥0∞)*δ≠⊤ := ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
  have H := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite,fd⟩) reduce
  rw [ENNReal.toReal_add finite fd] at H
  simp only [δ,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (by positivity : 0≤(1/2:ℝ)^s)] at H
  exact H.trans (add_le_add_left (direct p k h l r e s hl hr apart hw tight he hh hlen hp cop _) _)
end Foundations.GQIDPassive
