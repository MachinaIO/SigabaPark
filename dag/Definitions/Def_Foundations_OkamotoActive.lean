import Definitions.Def_Foundations_SigmaActiveFork
import Definitions.Def_Foundations_RepeatedID

/-! # Active identification for Okamoto representations
Boneh–Shoup v0.6, Theorem 19.23, p. 795. The base h is the discrete-log
challenge. The inverter generates a representation, runs the probing phase,
rewinds the impersonator and divides the difference of the first coordinates
by the difference of the second coordinates. -/
namespace Foundations.OkamotoActive
open Cslib Probability SigmaCompose SigmaImpersonation SigmaSelection SigmaActiveFork
open scoped ENNReal
open Crypto.Protocols.SigmaProtocol RepeatedID
variable {q : ℕ} [Fact q.Prime] {C G S : Type} [Fintype C] [Nonempty C] [DecidableEq C]
variable [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
abbrev F (q : ℕ) := ZMod q
abbrev W (q : ℕ) := F q × F q
variable (ι : C ↪ F q) (g : G)
noncomputable def protocol : Protocol C (W q) (G × G) G (W q) where
  rel w y := w.1 • g + w.2 • y.1 = y.2
  prover w y := ((okamoto ι g y.1).commit w y.2).map fun a => (a.1,(okamoto ι g y.1).respond w y.2 a.2)
  accept y t c z := (okamoto ι g y.1).Accepts y.2 t c z
  extract _ _ c z d w := linearExtract ι () () c z d w
  sim y c := linearSimulate (fun _ => (LinearMap.toSpanSingleton (F q) G g).coprod
    (LinearMap.toSpanSingleton (F q) G y.1)) id ι y.2 c

theorem sound : (protocol ι g).Sound := by
  intro y t c z d w hn ha hb
  exact okamoto_specialSoundness (ι:=ι) (g:=g) (h:=y.1) y.2 t c z d w hn ha hb

abbrev Attack (C G S : Type) (q : ℕ) := Adversary C (G × G) G (W q) S 1
variable (A : Attack C G S q) (probe : W q → G × G → PMF S)
def pub (h : G) (a b : F q) := (h,a • g + b • h)
noncomputable def start (h : G) (a b : F q) := (probe (a,b) (pub g h a b)).map (pub g h a b,·)
noncomputable def bases := (Probability.PMF.uniformOfFintype (F q)).map fun d => d • g
noncomputable def coins (b : F q) := (bases (q:=q) g).bind fun h =>
  (Probability.PMF.uniformOfFintype (F q)).bind fun a => start g probe h a b

theorem hidden (wi : ∀ w w' y, (protocol ι g).rel w y → (protocol ι g).rel w' y → probe w y=probe w' y)
    (b : F q) : coins g probe b = coins g probe 0 := by
  simp only [coins,bases,PMF.bind_map,Function.comp_def]
  congr 1
  funext d
  conv_rhs => enter [1];rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight (b*d))]
  rw [PMF.bind_map]
  congr 1
  funext a
  have he : pub g (d • g) a b = pub g (d • g) (a+b*d) 0 := by simp [pub,add_smul,smul_smul]
  simp only [Function.comp_apply,Equiv.coe_addRight, start,he]
  rw [wi (a,b) (a+b*d,0) _ (by change _= _;simp [pub,add_smul,smul_smul]) (by rfl)]

noncomputable def recovered (μ : PMF ((G × G) × S)) :=
  (Forking.fork μ (run (protocol ι g) A)).map (recover (r:=1) (protocol ι g))

noncomputable def getLog (h : G) (a b : F q) (o : Option ((G × G) × W q)) : Option (F q) :=
  o.bind fun v => if b≠v.2.2 ∧ v.2.1 • g + v.2.2 • h=(pub g h a b).2
    then some ((a-v.2.1)/(v.2.2-b)) else none

noncomputable def inverter (h : G) : PMF (Option (F q)) :=
  (Probability.PMF.uniformOfFintype (F q)).bind fun b =>
  (Probability.PMF.uniformOfFintype (F q)).bind fun a =>
    (recovered ι g A (start g probe h a b)).map (getLog g h a b)

noncomputable def game := (bases (q:=q) g).bind fun h =>
  (inverter ι g A probe h).map fun out => out.any fun d => decide (d • g=h)
theorem saved (h : G) (a b : F q) (k : G × G) (w : W q)
    (hw : some (k,w)∈(recovered ι g A (start g probe h a b)).support) :
    k=pub g h a b := by
  obtain ⟨o,ho,eq⟩ := (PMF.mem_support_map_iff ..).mp hw
  rcases o with _ | ⟨j,t,u⟩
  · cases eq
  · have he : t.1=k := congrArg Prod.fst (Option.some.inj eq)
    obtain ⟨s,hs,_,_,_,_,ha,_⟩ := Forking.mem_support_fork ho
    rw [←he,(successful _ _ ha).1]
    obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hs
    rfl

theorem one_run (gen : Function.Injective (fun a : F q => a • g)) (d a b : F q) :
    let h := d • g
    let μ := recovered ι g A (start g probe h a b)
    (μ.map (getLog g h a b)).map (fun out => out.any fun e => decide (e • g=h)) =
    μ.map fun o => test false b (readLabel (protocol ι g) Prod.snd o) := by
  classical
  dsimp only
  rw [PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  intro o ho
  rcases o with _ | ⟨k,w⟩
  · rfl
  · obtain rfl := saved ι g A probe _ a b k w ho
    by_cases hv : w.1 • g + w.2 • (d • g)=(pub g (d • g) a b).2
    · by_cases hn : b=w.2
      · subst b
        simp only [pub,add_left_inj] at hv
        simp [Function.comp_def,getLog,readLabel,protocol,pub,test,hv]
      · have eq := representation_log g (d • g) gen d a b w.1 w.2 rfl hv.symm hn
        change w.1 • g + w.2 • (d • g) = a • g + b • (d • g) at hv
        simp [Function.comp_def,getLog,readLabel,protocol,pub,test,hn,eq,hv]
    · simp [Function.comp_def,getLog,readLabel,protocol,pub,test] at hv ⊢
      simp [hv]

theorem as_trial (gen : Function.Injective (fun a : F q => a • g)) :
    game ι g A probe = trial (fun b => recovered ι g A (coins g probe b))
      (readLabel (protocol ι g) Prod.snd) false := by
  unfold game trial
  simp only [inverter, PMF.map_bind]
  rw [PMF.bind_comm]
  congr 1
  funext b
  simp only [coins,bases,PMF.bind_map,Function.comp_def,recovered,Forking.fork,
    Probability.PMF.monad_bind_eq_bind,PMF.bind_bind,PMF.map_bind]
  congr 1
  funext d
  congr 1
  funext a
  simpa only [recovered,Forking.fork,Probability.PMF.monad_bind_eq_bind,PMF.map_bind] using
    one_run ι g A probe gen d a b

theorem inversion (gen : Function.Injective (fun a : F q => a • g))
    (wi : ∀ w w' y, (protocol ι g).rel w y → (protocol ι g).rel w' y → probe w y=probe w' y) :
    let ε := (Forking.accept (coins g probe 0) (run (protocol ι g) A) true).toReal
    (ε^2-ε/Fintype.card C)*(1-1/(q:ℝ)) ≤ (game ι g A probe true).toReal := by
  dsimp only
  rw [as_trial ι g A probe gen,independent_trial _ 0 (fun b => congrArg (recovered ι g A) (hidden ι g probe wi b)),
    ENNReal.toReal_mul]
  simp only [read_valid]
  have hf : (factor (I:=F q) false).toReal=1-1/(q:ℝ) := by
    have hq : 1 ≤ (q:ℝ≥0∞) := by exact_mod_cast (Fact.out : q.Prime).one_le
    simp [factor,F,ENNReal.toReal_sub_of_le (ENNReal.inv_le_one.mpr hq) (by simp),one_div]
  rw [hf]
  have ht := tight (protocol ι g) A (sound ι g) (coins g probe 0)
  have hpos : 0 ≤ 1-1/(q:ℝ) := hf ▸ (ENNReal.toReal_nonneg (a:=factor (I:=F q) false))
  simpa [recovered] using mul_le_mul_of_nonneg_right ht hpos
theorem honest_inversion (gen : Function.Injective (fun a : F q => a • g))
    (wi : ∀ w w' y, (protocol ι g).rel w y → (protocol ι g).rel w' y → probe w y=probe w' y) :
    let ε := (Forking.accept ((Probability.PMF.uniformOfFintype (F q)).bind (coins g probe)) (run (protocol ι g) A) true).toReal
    (ε^2-ε/Fintype.card C)*(1-1/(q:ℝ)) ≤ (game ι g A probe true).toReal := by
  have hcoins : (Probability.PMF.uniformOfFintype (F q)).bind (coins g probe) = coins g probe 0 := by
    have eq : coins g probe = fun _ => coins g probe 0 := funext (hidden ι g probe wi)
    conv_lhs => rw [eq]
    simp
  rw [hcoins]
  exact inversion ι g A probe gen wi
end Foundations.OkamotoActive
