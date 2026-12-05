import Definitions.Def_Foundations_IDDirectTransfer
import Definitions.Def_Foundations_GQDirectTape
import Definitions.Def_Foundations_GQProverGame

/-! # Inverting RSA from an arbitrary three-channel GQ impersonator
Boneh–Shoup, Examples 19.5–19.6 and Theorem 19.14. The attack can issue any
sequence of begin/open/finish queries and malformed packets. The verifier draws
h fair bits. Its state stores a bounded representation of the original commitment.
The root arithmetic does not receive the hidden commitment or any attacker coins. -/
namespace Foundations.GQThreeChannel
open SigabaNeo SigabaNeo.Lattices.Algo Cslib GQTape IDDirectBridge
open scoped ENNReal
def Good {n : ℕ} (w h e : ℕ) (keep : W → W) (y : U n) (u c z : W) :=
  ∃ (t b : U n) (d : Fin e),keep u=word w t ∧ c=toBits h d.val ∧ z=word w b ∧ d.val<2^h ∧ b^e=t*y^d.val
open Classical in
noncomputable def root {n : ℕ} (w e : ℕ) (y : U n) (raw : W) :=
  decide (∃ u : U n,u^e=y ∧ raw=word w u)
noncomputable def solve (p : ID.Params) (w h n e : ℕ) (A : Machine 3) (y : U n) :=
  ((GQDirectTape.inverter p w h n e A).run (word w y)).map (root w e y)

attribute [local irreducible] GQDirectTape.finish
theorem point (p : ID.Params) (I : Impl ID.sig) (w h n e : ℕ) [NeZero n]
    (hn : 1<n) (hw : n<2^w) (hh : 0<h) (hp : e.Prime) (y : U n) (sk : W)
    (keep : W → W) (hl : Laws p I h (word w y) keep (Good w h e keep y)) (A : Machine 3) :
    let ε := (win p I (word w y) sk A true).toReal
    ε^2-ε/2^h≤(solve p w h n e A y true).toReal := by
  let vk := word w y
  let F := fun o => ((GQDirectTape.finish w h n e).M.run (encodeTuple [o,vk])).map (root w e y)
  have wide : vk.length=w := by simp [vk,word]
  have law : solve p w h n e A y=feed p h A vk F := by
    change ((GQDirectTape.wrap w h n e (GQDirectTape.replay p w h A)).M.run vk).map _=_
    rw [GQDirectTape.run _ _ _ _ _ _ wide,PMF.map_bind,feed,wide];rfl
  rw [law]
  apply (fork_bound p I vk sk h keep _ hl A).trans
  apply ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (PMF.coe_le_one _ _))
  apply transfer p I vk sk h keep _ hl A F
  rintro u c z d t ⟨T,b,i,ut,rfl,rfl,hi,acc⟩ ⟨T',b',j,ut',rfl,rfl,hj,acc'⟩ ne
  have eq := word_inj w n hw (ut.symm.trans ut')
  subst T'
  have diff : i≠j := fun e => ne (e ▸ rfl)
  obtain ⟨x,hx,L⟩ := GQDirectTape.recover w h n e y T b b' i j hn hw hh hp hi hj diff acc acc'
  change (((GQDirectTape.finish w h n e).M.run _).map (root w e y)) true=1
  dsimp only [GQDirectTape.passes,GQDirectTape.pass] at L
  dsimp only [vk]
  rw [L,PMF.pure_map,show root w e y (word w x)=true by simp only [root,decide_eq_true_eq];exact ⟨x,hx,rfl⟩,PMF.pure_apply_self]

def key {n : ℕ} (w e : ℕ) (s : U n) := (word w (s^e),word w s)
noncomputable def honest (p : ID.Params) (I : Impl ID.sig) (w n e : ℕ) (A : Machine 3) (s : U n) :=
  win p I (key w e s).1 (key w e s).2 A

attribute [local irreducible] solve win Good GQDirectTape.inverter
set_option maxHeartbeats 500000 in
theorem uniform (p : ID.Params) (I : Impl ID.sig) (w h n e : ℕ) [NeZero n]
    (hn : 1<n) (hw : n<2^w) (hh : 0<h) (hp : e.Prime) (cop : (Nat.card (U n)).Coprime e)
    (keep : W → W) (hl : ∀ y : U n,Laws p I h (word w y) keep (Good w h e keep y)) (A : Machine 3) :
    let U₀ := Probability.PMF.uniformOfFintype (U n)
    let ε := (U₀.bind (honest p I w n e A) true).toReal
    ε^2-ε/2^h≤(U₀.bind (solve p w h n e A) true).toReal := by
  intro U₀ ε
  have per (s : U n) := point p I w h n e hn hw hh hp (s^e) (word w s) keep (hl _) A
  have lower := GQProverGame.average U₀ (honest p I w n e A) (fun s => solve p w h n e A (s^e)) h per
  have pow := congrArg (fun μ : PMF (U n) => μ.bind (solve p w h n e A)) (PreimageSigma.gq_public_key n e cop)
  rw [PMF.bind_map] at pow
  exact lower.trans_eq (congrArg (fun d : PMF Bool => (d true).toReal) pow)
end Foundations.GQThreeChannel
