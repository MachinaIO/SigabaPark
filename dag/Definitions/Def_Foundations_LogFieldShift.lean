import Definitions.Def_Foundations_LogShift
import Definitions.Def_Foundations_ShamirRoot
import Definitions.Def_Foundations_Impl_Schnorr

/-! # Compiled randomization of a prime-field discrete-log challenge
Boneh–Shoup Theorem 10.2, pp. 411–412. For an encoded runtime challenge
the sampler saves the T fair bits and computes the product with the generator
to that random power. The group order need not divide the dyadic sample size.
-/
namespace Foundations.LogFieldShift
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open GlueP GGMHM ShamirRoot
abbrev ZP := DLog.ZpParams
def cap (L T : ℕ) := 32*(L+T+2)

def prepare (P : ZP) (T : ℕ) : Prog 42 :=
  putW 2 (toBits P.width P.p) ⨾ putW 3 (toBits P.width (P.g%P.p)) ⨾
  .prim (.copy 4 38) ⨾ frmL 5 (cap P.width T) [2,1,3,4] ⨾ frmL 41 (cap P.width T) [5,38]

theorem flags (P : ZP) (T : ℕ) : (prepare P T).LoopFree ∧ (prepare P T).CoinFree :=
  ⟨⟨loopFree_putW ..,loopFree_putW ..,trivial,lf_frmL ..,lf_frmL ..⟩,
    SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..) (SchnorrM.SchnorrImpl.cf_seq (coinFree_putW ..)
      (SchnorrM.SchnorrImpl.cf_seq rfl (SchnorrM.SchnorrImpl.cf_seq (cf_frmL ..) (cf_frmL ..))))⟩

noncomputable def sampler (P : ZP) (T : ℕ) := parseCM [1] T (prepare P T) (cap P.width T) (cap P.width T)

theorem sample_cost (P : ZP) (T : ℕ) : (sampler P T).cost ≤ KM*(100*cap P.width T+100)^2 := by
  apply (cost_parseCM_le _ _ (flags ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [prepare,cap,pcount,pcount_putW,pcount_frmL];omega

def argument (P : ZP) (x s : List Bool) :=
  encodeTuple [encodeTuple [toBits P.width P.p,x,toBits P.width (P.g%P.p),s],s]

theorem sample_run (P : ZP) (T : ℕ) (x : List Bool) (hx : x.length = P.width) :
    (sampler P T).run (encodeTuple [x]) = (uniformWord T).map (argument P x) := by
  rw [sampler,run_parseCM _ (by unfold Reserved;decide) _ _ (flags ..).1 (flags ..).2 _ _ [x] rfl
    (by simp [cap,hx];omega) (by simp [encodeTuple_cons,encodeTuple_nil,cap,hx];omega)]
  apply Probability.PMF.map_congr_on_support
  intro s hs
  have hl := BitString.length_of_mem_support_uniformList hs
  simp only [prepare,run_seq,run_putW,run_prim,Prim.apply]
  rw [run_frmL_full 5 _ [2,1,3,4] _ (by decide) (by decide) (by simp [ld,updApp,hx,hl,cap];omega)]
  rw [run_frmL 41 _ [5,38] _ (by decide) (by decide) (by
    simp [ld,updApp,clrL,hx,hl,cap,encodeTuple_cons,encodeTuple_nil];omega)]
  simp [argument,ld,updApp,clrL]

noncomputable def power (L T : ℕ) : Stage :=
  seq ⟨AccumulatorPower.machine L T, RSATDF.FSI.costF*(L+T+1)^4,AccumulatorPower.cost ..⟩ (unbox L)

noncomputable def draw (P : ZP) (T : ℕ) : Stage :=
  seq ⟨sampler P T,KM*(100*cap P.width T+100)^2,sample_cost ..⟩
    (first (cap P.width T) (power P.width T))

def encoding (P : ZP) [NeZero P.q] (a : ZMod P.q) := P.elt a.val

theorem elt_bits (P : ZP) [NeZero P.q] (a : ZMod P.q) :
    encoding P a = toBits P.width (P.g^a.val%P.p) := by
  simp [encoding,DLog.ZpParams.elt,DHM.bitsLE_eq_toBits,DLog.powMod_eq]

theorem product_val (P : ZP) [NeZero P.q] (h : P.Valid) (a : ZMod P.q) (k : ℕ) :
    (P.g^a.val%P.p)*(P.g%P.p)^k%P.p = P.g^(a+(k : ZMod P.q)).val%P.p := by
  haveI : NeZero P.p := ⟨h.1.ne_zero⟩
  have eq : Schnorr.gen P ^ (a+(k : ZMod P.q)).val = Schnorr.gen P ^ (a.val+k) := by
    apply (Schnorr.gen_pow_eq_iff h ..).2
    simp [Nat.cast_add]
  have he := congrArg ZMod.val eq
  rw [SchnorrM.SchnorrImpl.val_gen_pow,SchnorrM.SchnorrImpl.val_gen_pow] at he
  rw [he,pow_add]
  exact ((Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow k))

theorem power_run (P : ZP) [NeZero P.q] (h : P.Valid) (T : ℕ) (a : ZMod P.q) (s : List Bool) (hs : s.length=T) :
    (first (cap P.width T) (power P.width T)).M.run (argument P (encoding P a) s) =
      PMF.pure (encodeTuple [encoding P (a + (val s : ℕ)),s]) := by
  have hn : P.p < 2^P.width := Nat.lt_log2_self
  have hw : val s < 2^T := by rw [← hs];exact val_lt _
  have toS : toBits T (val s) = s := by rw [← hs,toBits_val]
  apply carried
  · simp [elt_bits,encodeTuple_cons,encodeTuple_nil,cap,hs];omega
  · rw [power,elt_bits,elt_bits]
    have hr := AccumulatorPower.run_machine P.width T P.p (P.g^a.val%P.p) (P.g%P.p) (val s)
      hn (Nat.mod_lt _ h.1.pos) (Nat.mod_lt _ h.1.pos) hw
    rw [AccumulatorPower.input,toS] at hr
    rw [followed _ _ _ _ hr,unbox,AccumulatorBinding.unbox_run,product_val P h]

theorem randomize (P : ZP) [NeZero P.q] (h : P.Valid) (T : ℕ) (a : ZMod P.q) :
    (draw P T).M.cost ≤ (draw P T).bound ∧
    (draw P T).M.run (encodeTuple [encoding P a]) = (uniformWord T).map
      (fun s => encodeTuple [encoding P (a+(val s : ℕ)),s]) := by
  refine ⟨(draw P T).cost,?_⟩
  have hl : (encoding P a).length=P.width := by simp [elt_bits]
  rw [draw,ShamirRoot.seq,Machine.run_andThenLin]
  change ((sampler P T).run _).bind _ = _
  rw [sample_run P T _ hl,PMF.bind_map,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro s hs
  exact power_run P h T a s (BitString.length_of_mem_support_uniformList hs)

end Foundations.LogFieldShift
