import Definitions.Def_Foundations_AccumulatorPower
import Definitions.Def_Foundations_BezoutInverseMachine
import Definitions.Def_Foundations_Compose

/-!
# Extracting roots from both signs of an accumulator opening

The 47-tape submachine computes the inverse of the membership witness modulo
the runtime modulus. The 42-tape submachine selects the witness or its inverse,
reduces the selected word and computes the coefficient times the selected
base to the exponent magnitude. The first frame carries the Euclid input
(a concatenation of two L-bit words). The remaining frames contain the sign,
original witness, modulus, coefficient and exponent. This redundant encoding
lets the two submachines share the witness and modulus.
-/

namespace Foundations.AccumulatorSignedPower

open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo SigabaNeo.Tape.Prog Cslib Turing
open Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl Foundations.RSATDF.FSI

def loader (L E : ℕ) : Prog 42 :=
  rd 7 L [] ⨾ rd 8 1 [] ⨾ rd 9 L [] ⨾ rd 3 L [false] ⨾
  rd 12 L [false] ⨾ rd 5 E [] ⨾ NumberKit.emitW 4 (toBits (L+1) 1) ⨾
  ifBit 8 (cp 6 7) (cp 6 9)

def arithmetic : Prog 42 := map uM ModArith.mulModP ⨾ cp 4 12 ⨾ map uP ModArith.powModP

def cap (L E : ℕ) := 8*L+2*E+8
def fullCap (L E : ℕ) := 10*L+2*E+8

noncomputable def tailM (L E : ℕ) := machB 0 (loader L E) arithmetic (post L) (cap L E)

noncomputable def machine (L E : ℕ) :=
  (Carry.onFirst (BezoutInverseMachine.machine L) (fullCap L E)).andThenLin (tailM L E)

def rest (L E n b a k : ℕ) (neg : Bool) :=
  encodeTuple [[neg],toBits L a,toBits L n,toBits L b,toBits E k]

def input (L E n b a k : ℕ) (neg : Bool) :=
  MultiTapeTM.frame (toBits L a ++ toBits L n) ++ rest L E n b a k neg

theorem shape (L E : ℕ) : Shape 0 (loader L E) arithmetic (post L)
    (13*L+3*E+30) (3*L+3) where
  lf_setup := ⟨lf_rd ..,lf_rd ..,lf_rd ..,lf_rd ..,lf_rd ..,lf_rd ..,
    DHM.lf_emitW ..,trivial,trivial⟩
  cf_setup := cf_seq (cf_rd ..) (cf_seq (cf_rd ..) (cf_seq (cf_rd ..) (cf_seq
    (cf_rd ..) (cf_seq (cf_rd ..) (cf_seq (cf_rd ..) (cf_seq (NumberKit.coinFree_emitW ..) rfl))))))
  wf_setup := ⟨wf_rd ..,wf_rd ..,wf_rd ..,wf_rd ..,wf_rd ..,wf_rd ..,
    NumberKit.wf_emitW ..,trivial,trivial⟩
  ng_core := rfl
  wf_core := wf_of_wfB (by decide)
  tbC_core := by decide
  tbD_core := by decide
  lf_post := lf_post L
  cf_post := cf_post L
  wf_post := wf_post L
  pc_pre := by simp [loader,pcount,pcount_rd,DHM.pcount_emitW,cp]; omega
  pc_post := (pcount_post _).le

theorem tail_cost (L E : ℕ) : (tailM L E).cost ≤ costF * (L+E+1)^4 := by
  apply cost_assembly _ rfl
  apply mach_cost_le (shape L E)
  · simp [arithmetic,Prog.size,cp,size_map,(ModArith.bounds_mulModP 0).2.2,
      (ModArith.bounds_powModP 0).2.2,Prim.pad]
  · unfold cap; omega
  · unfold cap; omega

def bound (L E : ℕ) :=
  500000 * (Carry.onFirstFactor (fullCap L E) * BezoutInverseMachine.bound L) *
    (costF * (L+E+1)^4)

theorem cost (L E : ℕ) : (machine L E).cost ≤ bound L E :=
  (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans
      (Nat.mul_le_mul_left _ (BezoutInverseMachine.cost L)))) (tail_cost L E))

private theorem compute (s : Store 42) (L n b k : ℕ) (base : List Bool)
    (hB : Blank19 s) (hn : n < 2^L) (h1n : 1 < n) (hb : b < n)
    (s3 : s 3 = toBits L n ++ [false]) (s4 : s 4 = toBits (L+1) 1)
    (s6 : s 6 = base) (s12 : s 12 = toBits L b ++ [false])
    (s5 : val (s 5) = k) (s1 : s 1 = []) :
    run (post L) (run arithmetic s) 1 = encodeTuple [toBits L (b*(val base)^k%n)] := by
  have v3 : val (s 3) = n := s3 ▸ val_pad1 hn
  have v4 : val (s 4) = 1 := by rw [s4,ModArith.toBits_lt_val (by rw [pow_succ]; omega)]
  have h3 : s 3 ≠ [] := by simp [s3]
  have l3 : (s 3).length = L+1 := by simp [s3]
  have carry : 2 * val (s 3) ≤ 2 ^ (s 3).length := by rw [v3,l3,pow_succ]; omega
  let reduced := ModArith.mulModW (s 3) (s 4) (s 6)
  have hred : run (map uM ModArith.mulModP) s = Function.update s 11 reduced :=
    ModArith.run_map_mulModP uM_inj s (fun i hi => hB _ (uM_sc i hi))
      (by change (s 4).length = (s 3).length; simp [s4,l3]) h3
      (by change val (s 4) < val (s 3); omega) carry
  have vR : val reduced = val base % n := by
    rw [show reduced = _ from rfl, ModArith.val_mulModW _ _ (by omega),v3,v4,s6,one_mul]
  let p := Function.update (Function.update s 11 reduced) 4 (s 12)
  have pB : Blank19 p := (hB.update (by decide) _).update (by decide) _
  have p3 : p 3 = s 3 := by simp [p]
  have p4 : p 4 = toBits L b ++ [false] := by simp [p,s12]
  have p11 : p 11 = reduced := by simp [p]
  have p5 : val (p 5) = k := by simp [p,s5]
  have p1 : p 1 = [] := by simp [p,s1]
  have vh : val (p 4) = b := p4 ▸ val_pad1 (lt_trans hb hn)
  have hp : run (map uP ModArith.powModP) p = Function.update p 10
      (ModArith.powModW (p 3) (p 4) (p 11) (p 5)) :=
    ModArith.run_map_powModP uP_inj p (fun i hi => pB _ (uP_sc i hi))
      (by change (p 11).length = (p 3).length; simp [p11,p3,reduced,ModArith.length_mulModW])
      (by change (p 4).length = (p 3).length; simp [p4,p3,l3])
      (p3 ▸ h3)
      (by change val (p 11) < val (p 3); rw [p11,p3,vR,v3]; exact Nat.mod_lt _ (by omega))
      (by change val (p 4) < val (p 3); simpa [p3,v3,vh] using hb)
      (by change 2*val (p 3) ≤ 2^(p 3).length; simpa [p3] using carry)
  rw [arithmetic,run_seq,hred,run_seq,run_copy]
  change run (post L) (run (map uP ModArith.powModP) p) 1 = _
  rw [hp]
  apply run_post_out L (L+1) _ (by omega) _ (by simp [p1])
  rw [Function.update_self,ModArith.powModW,p3,l3,vh,p11,vR,p5,v3]
  congr 1
  exact ((Nat.ModEq.refl b).mul ((Nat.mod_modEq _ _).pow k))


theorem run_tail (L E n b a k : ℕ) (neg : Bool) (inv : List Bool)
    (hi : inv.length = L) (hn : n < 2^L) (hn1 : 1 < n) (hb : b < n) (hk : k < 2^E) :
    (tailM L E).run (MultiTapeTM.frame inv ++ rest L E n b a k neg) =
      PMF.pure (encodeTuple [toBits L (b*(val (if neg then inv else toBits L a))^k%n)]) := by
  rw [tailM,run_machB (shape L E),BitString.uniformList_zero,PMF.pure_map,
    List.take_of_length_le (by simp [rest,cap,encodeTuple_cons,encodeTuple_nil,hi]; omega)]
  apply congrArg PMF.pure
  let s0 := Function.update (inputStore (0 : Fin 42) (MultiTapeTM.frame inv ++ rest L E n b a k neg)) 2 []
  let s1 := Function.update (Function.update s0 0 (encodeTuple [[neg],toBits L a,toBits L n,toBits L b,toBits E k])) (7 : Fin 42) (inv ++ [])
  have h1 : run (rd 7 L []) s0 = s1 := AccumulatorPower.readArg (by decide) _ _ _ _
    (by simp [s0,inputStore,rest,frame_append]) (by simp [s0,inputStore]) _ hi
  let s2 := Function.update (Function.update s1 0 (encodeTuple [toBits L a,toBits L n,toBits L b,toBits E k])) (8 : Fin 42) ([neg] ++ [])
  have h2 : run (rd 8 1 []) s1 = s2 := AccumulatorPower.readArg (by decide) _ _ _ _
    (by simp [s1]) (by simp [s1,s0,inputStore]) _ (by simp)
  let s3 := Function.update (Function.update s2 0 (encodeTuple [toBits L n,toBits L b,toBits E k])) (9 : Fin 42) (toBits L a ++ [])
  have h3 : run (rd 9 L []) s2 = s3 := AccumulatorPower.readArg (by decide) _ _ _ _
    (by simp [s2]) (by simp [s2,s1,s0,inputStore]) _ (by simp)
  let s4 := Function.update (Function.update s3 0 (encodeTuple [toBits L b,toBits E k])) (3 : Fin 42) (toBits L n ++ [false])
  have h4 : run (rd 3 L [false]) s3 = s4 := AccumulatorPower.readArg (by decide) _ _ _ _
    (by simp [s3]) (by simp [s3,s2,s1,s0,inputStore]) _ (by simp)
  let s5 := Function.update (Function.update s4 0 (encodeTuple [toBits E k])) (12 : Fin 42) (toBits L b ++ [false])
  have h5 : run (rd 12 L [false]) s4 = s5 := AccumulatorPower.readArg (by decide) _ _ _ _
    (by simp [s4]) (by simp [s4,s3,s2,s1,s0,inputStore]) _ (by simp)
  let s6 := Function.update (Function.update s5 0 (encodeTuple [])) (5 : Fin 42) (toBits E k ++ [])
  have h6 : run (rd 5 E []) s5 = s6 := AccumulatorPower.readArg (by decide) _ _ _ _
    (by simp [s5]) (by simp [s5,s4,s3,s2,s1,s0,inputStore]) _ (by simp)

  let s7 := Function.update s6 4 (toBits (L+1) 1)
  let s := Function.update s7 6 (if neg then inv else toBits L a)
  have h7 : run (NumberKit.emitW 4 (toBits (L+1) 1)) s6 = s7 := by
    simp [NumberKit.run_emitW,s7,s6,s5,s4,s3,s2,s1,s0,inputStore]
  have h8 : run (ifBit 8 (cp 6 7) (cp 6 9)) s7 = s := by
    cases neg <;> simp [s,s7,s6,s5,s4,s3,s2,s1,run_ifBit,run_copy,Tape.hd]
  change run (post L) (run arithmetic (run (loader L E) s0)) 1 = _
  rw [loader,run_seq,h1,run_seq,h2,run_seq,h3,run_seq,h4,run_seq,h5,run_seq,h6,run_seq,h7,h8]
  have hsBlank : Blank19 s := by
    dsimp only [s,s7,s6,s5,s4,s3,s2,s1]
    iterate 14 apply Blank19.update _ (by decide) _
    exact blank_init _
  apply compute s L n b k (if neg then inv else toBits L a) hsBlank hn hn1 hb
  all_goals simp [s,s7,s6,s5,s4,s3,s2,s1,s0,inputStore,ModArith.toBits_lt_val hk]

theorem run_machine (L E n b a k : ℕ) (neg : Bool) (hn : n < 2^L) (hn1 : 1 < n)
    (hb : b < n) (ha : a < n) (hc : a.Coprime n) (hk : k < 2^E) :
    (machine L E).run (input L E n b a k neg) = PMF.pure (encodeTuple
      [toBits L (b*(if neg then val (BezoutInverseMachine.coefficient L a n) else a)^k%n)]) := by
  have hi := ((RSATDF.InvModP.run_invProg L a n (lt_trans ha hn) hn hn1).2 hc).1
  rw [machine, Machine.run_andThenLin, input, Carry.run_onFirst _ _ _ _
      (by simp [fullCap,rest,encodeTuple_cons,encodeTuple_nil]; omega),
    BezoutInverseMachine.run_machine, PMF.pure_map,PMF.pure_bind,run_tail L E n b a k neg (BezoutInverseMachine.coefficient L a n) hi hn hn1 hb hk]
  cases neg <;> simp [ModArith.toBits_lt_val (lt_trans ha hn)]

/-- The root equation for arbitrary signed coefficients. -/
theorem extraction_spec (L E : ℕ) :
    (machine L E).cost ≤ bound L E ∧
    ∀ n : ℕ, ∀ [NeZero n], 1 < n → n < 2^L →
      ∀ (a b c g : (ZMod n)ˣ) (p : ℕ) (γ : ℤ),
        γ.natAbs < 2^E → p.Prime → a^p = c → b^p * c^γ = g →
        ∃ x < n, (machine L E).run
          (input L E n (b : ZMod n).val (a : ZMod n).val γ.natAbs (decide (γ < 0))) =
            PMF.pure (encodeTuple [toBits L x]) ∧ 1 < p ∧ (x : ZMod n)^p = (g : ZMod n) := by
  refine ⟨cost L E, ?_⟩
  intro n _ hn1 hn a b c g p γ hk hp hmem hnon
  let av := (a : ZMod n).val
  let bv := (b : ZMod n).val
  have ha : av < n := ZMod.val_lt _
  have hb : bv < n := ZMod.val_lt _
  have hcop := ZMod.val_coe_unit_coprime a
  obtain ⟨t, ht, hw⟩ : ∃ t : ℕ, t * av % n = 1 ∧
      val (Foundations.BezoutInverseMachine.coefficient L av n) = t :=
    ⟨_, ((Foundations.RSATDF.InvModP.run_invProg L av n (ha.trans hn) hn hn1).2 hcop).2, rfl⟩
  have hm : (t : ZMod n) * (a : ZMod n) = 1 := by
    have hcon : t*av ≡ 1 [MOD n] := ht.trans (Nat.mod_eq_of_lt hn1).symm
    have hc := (ZMod.natCast_eq_natCast_iff ..).mpr hcon
    simpa [av] using hc
  have hinv : (t : ZMod n) = (↑(a⁻¹) : ZMod n) := by
    calc
      _ = (t : ZMod n) * (a : ZMod n) * ↑(a⁻¹) := by simp [mul_assoc]
      _ = _ := by rw [hm,one_mul]
  let base := if decide (γ < 0) then t else av
  let x := bv * base^γ.natAbs % n
  have hmrun := run_machine L E n bv av γ.natAbs (decide (γ < 0)) hn hn1 hb ha hcop hk
  rw [hw] at hmrun
  refine ⟨x,Nat.mod_lt _ (by omega), hmrun,
    hp.one_lt,?_⟩
  have hx : (x : ZMod n) = ((b * a^γ : (ZMod n)ˣ) : ZMod n) := by
    cases γ with
    | ofNat k => simp [x,base,av,bv]
    | negSucc k => simp [x,base,av,bv,hinv,zpow_negSucc,← inv_pow]
  have hr : (b*a^γ)^p = g := by
    rw [mul_pow,← zpow_natCast (a^γ),← zpow_mul,mul_comm γ,zpow_mul,zpow_natCast,hmem,hnon]
  rw [hx]
  exact_mod_cast congrArg (fun u : (ZMod n)ˣ => (u : ZMod n)) hr

end Foundations.AccumulatorSignedPower
