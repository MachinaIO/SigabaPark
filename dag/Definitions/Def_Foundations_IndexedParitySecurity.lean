import Definitions.Def_Foundations_IndexedParityLaw

/-! # Native PRF security for the nonempty symmetric-difference XOR test
The reduction queries the base PRF at each changed indexed point once and
passes the concatenated replies to the clocked XOR checker. -/
namespace Foundations.IndexedParitySecurity
open SigabaNeo SigabaNeo.Tape Cslib PRFOutputBlocks IndexedParityTape IndexedParityLaw

noncomputable def checkerCost (p : PRF.Params) (t : ℕ) :=
  let q := params 0 p t
  (GGMHM.KM + 6*3^42*65*241)*(lim q+(core q p.outLen t).pcount+2)^2

noncomputable def cost (p : PRF.Params) (t : ℕ) (e : Fin t ↪ (Fin p.inLen → Bool)) :=
  Reduction.factor 0 p t e * checkerCost p t

theorem bound (p : PRF.Params) (I : Impl PRF.sig) (wf : PRF.WellFormed p I) (sec : PRF.Secure p I)
    (t : ℕ) (ht : 0<t) (e : Fin t ↪ (Fin p.inLen → Bool)) :
    prob (uniformWord p.keyLen) (fun k => ∑ i, block p I k (e i) = 0) ≤
      Real.sqrt ((cost p t e : ℝ)/2^p.secBits) + 1/(2:ℝ)^p.outLen := by
  let A := test p t
  let R := Reduction.red 0 p t e A
  have sh := sec R
  have hs := Reduction.red_cost 0 p t e A
  have cc : R.cost ≤ cost p t e := hs.trans (Nat.mul_le_mul_left _ (GlueP.cost_boundedM_le _ (flags (params 0 p t) p.outLen t).1 (lim (params 0 p t))))
  obtain ⟨r,i⟩ := exact_views 0 p I t e A
  have rl := Reduction.experiment 0 p t e A (PRF.realFun p I) (by
    intro g hg x hx y hy
    obtain ⟨k,hk,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    exact (wf k x (BitString.length_of_mem_support_uniformList hk) hx y hy).le)
  have il := Reduction.experiment 0 p t e A (PRF.idealFun p) (by
    intro g hg x _ y hy
    obtain ⟨f,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hg
    rw [(PMF.mem_support_pure_iff ..).mp hy]; exact (PRF.funWord_length _).le)
  unfold R at sh
  rw [rl,il,r,i,PRPSwitch.outputsOne_map,PRPSwitch.outputsOne_map] at sh
  change IndistBits p.secBits _ (A.acceptProb _) (A.acceptProb _) at sh
  rw [show A = test p t from rfl,real p I wf,ideal p t ht] at sh
  unfold IndistBits at sh
  have sq : (prob (uniformWord p.keyLen) (fun k => ∑ i, block p I k (e i) = 0) - 1/(2:ℝ)^p.outLen)^2 ≤ (cost p t e : ℝ)/2^p.secBits := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^p.secBits)).2
    (by rw [mul_comm]; exact sh.trans (by exact_mod_cast cc))
  have root := Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq_eq_abs] at root
  linarith [le_abs_self (prob (uniformWord p.keyLen) (fun k => ∑ i, block p I k (e i) = 0) - 1/(2:ℝ)^p.outLen)]

end Foundations.IndexedParitySecurity
