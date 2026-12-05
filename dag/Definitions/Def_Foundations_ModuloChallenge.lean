import SigabaNeoStd.Machines.Prog.Lookup
import Definitions.Def_Foundations_DH_Machines
import Definitions.Def_Foundations_PRG
import Definitions.Def_Foundations_FiniteDist
import SigabaNeoStd.Machines.Compose.LinCost

/-! An explicit converter for the framed PRG decision challenge in Example 3.3.
It consumes the parameters and output frame, reduces the output modulo q using
the modular multiplier and returns the binary representation of the residue. -/

namespace Foundations.ModuloChallenge

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing

def prefixLen (p : PRG.Params) := (MultiTapeTM.frame (PRG.paramsWord p)).length
def W (p : PRG.Params) := p.outLen+2
def setup (p : PRG.Params) (q : ℕ) : Prog 34 :=
  NumberKit.dropN 0 (prefixLen p) ⨾ DHM.unframeN 2 0 p.outLen ⨾
  putW 3 (toBits (W p) q) ⨾ putW 4 (toBits (W p) (1%q))
def core : Prog 34 := map DHM.uRed ModArith.mulModP
def post : Prog 34 := .prim (.copy 1 7)
def inputLen (p : PRG.Params) := prefixLen p + 2*p.outLen+1
def prepCount (p : PRG.Params) := prefixLen p + 3*p.outLen + 2*W p + 5

noncomputable def converter (p : PRG.Params) (q : ℕ) :=
  DHM.mach 0 (setup p q) core post (inputLen p) (prepCount p) 1

theorem shape (p : PRG.Params) (q : ℕ) :
    DHM.Shape 0 (setup p q) core post (prepCount p) 1 where
  lf_setup := ⟨DHM.lf_dropN ..,DHM.lf_unframeN ..,loopFree_putW ..,loopFree_putW ..⟩
  cf_setup := by
    have h₁ := NumberKit.coinFree_dropN (k := 34) 0 (prefixLen p)
    have h₂ := DHM.cf_unframeN (k := 34) 2 0 p.outLen
    have h₃ := coinFree_putW (k := 34) 3 (toBits (W p) q)
    have h₄ := coinFree_putW (k := 34) 4 (toBits (W p) (1%q))
    simp only [setup,CoinFree,coinFreeB,Bool.and_eq_true] at *
    exact ⟨h₁,h₂,h₃,h₄⟩
  wf_setup := ⟨NumberKit.wf_dropN ..,DHM.wf_unframeN ..,wf_putW ..,wf_putW ..⟩
  ng_core := rfl
  wf_core := WF.map DHM.uRed_inj ModArith.wf_mulModP
  tbC_core := by rw [core,tbC_map,ModArith.tbC_mulModP]; decide
  tbD_core := by rw [core,tbD_map,ModArith.tbD_mulModP]; decide
  lf_post := trivial
  cf_post := rfl
  wf_post := trivial
  pc_pre := by simp [setup,pcount,DHM.pcount_dropN,DHM.pcount_unframeN,prepCount,length_toBits]; omega
  pc_post := by decide

def bound (p : PRG.Params) : ℕ :=
  let S := 60*prepCount p + core.size + 64
  DHM.clockOf (inputLen p) (prepCount p) 1 + 846*3^34*S^2

theorem cost_converter (p : PRG.Params) (q : ℕ) : (converter p q).cost ≤ bound p := by
  rw [converter,DHM.cost_mach]
  apply Nat.add_le_add_left
  apply DHM.descLen_le
  have h := DHM.size_le_of_loopFree (p := DHM.coinsP 2 11 0 ⨾ setup p q)
    ⟨DHM.lf_coinsP ..,(shape p q).lf_setup⟩
  have hc := (shape p q).pc_pre
  simp only [pcount,DHM.pcount_coinsP] at h
  simp only [DHM.mprog,size,post,Prim.pad]
  simp only [size] at h
  omega

theorem run_converter (p : PRG.Params) (q : ℕ) [NeZero q] (hq : q ≤ 2^p.outLen)
    (x : List Bool) (hl : x.length = p.outLen) :
    (converter p q).run (PRG.challengeWord p x) = PMF.pure (toBits (W p) (val x % q)) := by
  have hi : (PRG.challengeWord p x).length ≤ inputLen p := by
    simp [PRG.challengeWord,encodeTuple_cons,encodeTuple_nil,prefixLen,inputLen,length_frame,hl]; omega
  rw [converter,DHM.run_mach (shape p q) _ hi,BitString.uniformList_zero,PMF.pure_map]
  let s := inputStore (0:Fin 34) (PRG.challengeWord p x)
  let t := Function.update s (2:Fin 34) ([] : List Bool)
  have e0 : t 0 = MultiTapeTM.frame (PRG.paramsWord p) ++ MultiTapeTM.frame x := by
    simp [s,t,inputStore,PRG.challengeWord,encodeTuple_cons,encodeTuple_nil]
  let t₁ := Function.update t 0 ((t 0).drop (prefixLen p))
  have e1 : t₁ 0 = MultiTapeTM.frame x ++ [] := by simp [t₁,e0,prefixLen]
  have er := DHM.run_unframeN (k := 34) (o := 2) (x := 0) (by decide) x [] t₁ e1
  rw [hl] at er
  let t₂ := Function.update (Function.update t₁ 2 (t₁ 2 ++ x)) 0 []
  let t₃ := Function.update (Function.update t₂ 3 (toBits (W p) q)) 4 (toBits (W p) (1%q))
  have prep : run (setup p q) t = t₃ := by
    simp only [setup,run_seq,NumberKit.run_dropN,run_putW]
    change Function.update (Function.update (run _ t₁) _ _) _ _ = _
    rw [er]
  have hB : DHM.Blank11 t₃ := by
    intro i hi'
    have h (j : Fin 34) (hj : j.val < 11) : i ≠ j := by intro h; subst i; omega
    simp [t₃,t₂,t₁,t,s,inputStore, Function.update_of_ne,h 4 (by decide),h 3 (by decide),
      h 2 (by decide),h 0 (by decide)]
  have hq' : q < 2^(W p) := by unfold W; rw [pow_add]; have := Nat.two_pow_pos p.outLen; omega
  have h2 : 2*q ≤ 2^(W p) := by unfold W; rw [pow_add]; omega
  have h1 := Nat.mod_lt 1 (NeZero.pos q)
  have qm := ModArith.toBits_lt_val hq'
  have om := ModArith.toBits_lt_val (h1.trans hq')
  have rt := DHM.run_red t₃ hB (by simp [t₃,length_toBits])
    (by intro he; have := congrArg List.length he; simp [t₃,length_toBits,W] at this)
    (by simpa [t₃,qm,om] using h1) (by simpa [t₃,qm,length_toBits] using h2)
  change PMF.pure (run post (run core (run (setup p q) t)) 1) = _
  rw [prep,core,rt]
  simp [post,run_prim,Prim.apply,ModArith.mulModW,t₃,t₂,t₁,t,qm,om,length_toBits,Nat.mod_mul_mod]

end Foundations.ModuloChallenge

namespace Foundations.ModuloChallenge
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Cslib.Probability.PMF
noncomputable def words (p : PRG.Params) (im : Impl PRG.sig) :=
  (uniformWord p.seedLen).bind (PRG.gen p im)
def reduce (p : PRG.Params) (q : ℕ) (w : List Bool) := toBits (W p) (val w % q)
def residue (p : PRG.Params) {q : ℕ} [NeZero q] (z : ZMod q) := toBits (W p) z.val

theorem transfer (p : PRG.Params) (q : ℕ) [NeZero q] (hq : q ≤ 2^p.outLen)
    (μ : PMF (List Bool)) (hμ : ∀ x ∈ μ.support, x.length = p.outLen) (A : Machine) :
    ((converter p q).andThenLin A).acceptProb (μ.map (PRG.challengeWord p)) =
      A.acceptProb (μ.map (reduce p q)) := by
  rw [Machine.acceptProb_andThenLin,PMF.bind_map]
  congr 1
  apply bind_congr_on_support
  intro x hx
  exact run_converter p q hq x (hμ x hx)

theorem secure_interval (p : PRG.Params) (im : Impl PRG.sig) (q : ℕ) [NeZero q]
    (hq : q ≤ 2^p.outLen) (hf : PRG.WellFormed p im) (hs : PRG.Secure p im) (A : Machine) :
    |A.acceptProb ((words p im).map (reduce p q)) -
      A.acceptProb ((uniformOfFintype (ZMod q)).map (residue p))| ≤
      Real.sqrt ((500000*(bound p : ℝ)*A.cost) / 2^p.secBits) +
        ((2^p.outLen % q : ℕ) : ℝ)/(2:ℝ)^p.outLen := by
  let B := (converter p q).andThenLin A
  let U := uniformWord p.outLen
  have hr : PRG.realInstance p im = (words p im).map (PRG.challengeWord p) := by
    simp [PRG.realInstance,words,PMF.map_bind]
  have hw (x) (hx : x ∈ (words p im).support) : x.length = p.outLen := by
    obtain ⟨s,hs',hx⟩ := (PMF.mem_support_bind_iff ..).mp hx
    exact hf s (BitString.length_of_mem_support_uniformList hs') x hx
  have hb := hs B
  unfold IndistBits at hb
  rw [hr,transfer p q hq _ hw,PRG.idealInstance,transfer p q hq _
    (fun _ h => BitString.length_of_mem_support_uniformList h)] at hb
  have hc : B.cost ≤ 500000*bound p*A.cost :=
    (Machine.cost_andThenLin_le_mul ..).trans (by gcongr; exact cost_converter p q)
  let x := A.acceptProb ((words p im).map (reduce p q)) - A.acceptProb (U.map (reduce p q))
  have hsq : x^2 ≤ (500000*(bound p : ℝ)*A.cost)/2^p.secBits := by
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm]
    exact hb.trans (by exact_mod_cast hc)
  have hx := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at hx
  let un := uniformOfFintype (Fin (2^p.outLen))
  let castR := fun v : Fin (2^p.outLen) => (v.val : ZMod q)
  have he : U.map (reduce p q) = (un.map castR).map (residue p) := by
    have t := congrArg (fun d : PMF ℕ => d.map (fun a => toBits (W p) (a%q))) (DHM.map_val_uniformList p.outLen)
    unfold reduce
    simpa only [U,uniformWord,reduce,un,castR,residue,PMF.map_comp,Function.comp_def,ZMod.val_natCast] using t
  have hy := (FiniteDist.machine_bound (un.map castR) (uniformOfFintype (ZMod q)) (residue p) A).trans
    (dist_map_natCast_uniformOfFintype_le (2^p.outLen) q)
  have tri := abs_sub_le (A.acceptProb ((words p im).map (reduce p q)))
    (A.acceptProb (U.map (reduce p q))) (A.acceptProb ((uniformOfFintype (ZMod q)).map (residue p)))
  apply tri.trans
  apply add_le_add hx
  rw [he]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hy
end Foundations.ModuloChallenge
