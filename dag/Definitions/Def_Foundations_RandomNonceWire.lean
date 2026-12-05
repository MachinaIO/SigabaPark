import Definitions.Def_Foundations_NonceDerivedCipher

/-! Wire operations for randomized encryption under a PRF-derived key.
The ciphertext includes the sampled nonce and the inner ciphertext. -/
namespace Foundations.RandomNonceWire
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM

def drawRoute (N : ℕ) : Prog 42 :=
  .prim (.copy 12 38) ⨾ frmL 7 N [9,10,11,12] ⨾ frmL 41 N [7,38]
def sealRoute (N : ℕ) : Prog 42 := frmL 7 N [10,9] ⨾ frmL 41 N [7]
def openRoute (N : ℕ) : Prog 42 := rdN 12 11 39 N ⨾ rdN 13 11 39 N ⨾ frmL 41 N [9,10,13,12]

theorem flags (N : ℕ) : (drawRoute N).LoopFree ∧ (drawRoute N).CoinFree ∧
    (sealRoute N).LoopFree ∧ (sealRoute N).CoinFree ∧ (openRoute N).LoopFree ∧ (openRoute N).CoinFree := by
  have a := cf_frmL (7:Fin 42) N [9,10,11,12]
  have b := cf_frmL (41:Fin 42) N [7,38]
  have c := cf_frmL (7:Fin 42) N [10,9]
  have d := cf_frmL (41:Fin 42) N [7]
  have e := cf_rdN (12:Fin 42) 11 39 N
  have f := cf_rdN (13:Fin 42) 11 39 N
  have g := cf_frmL (41:Fin 42) N [9,10,13,12]
  simp only [CoinFree] at *
  simp [drawRoute,sealRoute,openRoute,LoopFree,coinFreeB,lf_frmL,lf_rdN, *]

noncomputable def draw (N v : ℕ) := parseCM [9,10,11] v (drawRoute N) N N
noncomputable def sealM (N : ℕ) := parseM [9,10] (sealRoute N) N N
noncomputable def openM (N : ℕ) := parseM [9,10,11] (openRoute N) N N

def packet (pp k m z : List Bool) := encodeTuple [encodeTuple [pp,k,m,z],z]

theorem draw_law (N v : ℕ) (pp k m : List Bool) (h : 4*(pp.length+k.length+m.length+v+3) ≤ N) :
    (draw N v).run (encodeTuple [pp,k,m]) = (uniformWord v).map (packet pp k m) := by
  rw [draw,run_parseCM _ (by unfold Reserved;decide) _ _ (flags N).1 (flags N).2.1 _ _ _ rfl
    (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  apply Probability.PMF.map_congr_on_support
  intro z hz
  have hl : z.length=v := BitString.length_of_mem_support_uniformList hz
  rw [drawRoute,run_seq,run_seq,run_prim,run_frmL_full 7 N [9,10,11,12] _ (by decide) (by decide)
    (by simp [Prim.apply,Function.update_apply,ld,updApp];omega),run_frmL 41 N [7,38] _ (by decide) (by decide)
    (by simp [Prim.apply,Function.update_apply,clrL,ld,updApp,GGM.length_encodeTuple'];omega)]
  simp [Prim.apply,Function.update_apply,clrL,ld,updApp,packet]

theorem seal_law (N : ℕ) (c z : List Bool) (h : 4*(c.length+z.length+2) ≤ N) :
    (sealM N).run (encodeTuple [c,z]) = PMF.pure (encodeTuple [encodeTuple [z,c]]) := by
  rw [sealM,run_parseM _ (by unfold Reserved;decide) _ (flags N).2.2.1 (flags N).2.2.2.1 _ _ _ rfl
    (by simp;omega) (by simp [GGM.length_encodeTuple'];omega)]
  rw [sealRoute,run_seq,run_frmL_full 7 N [10,9] _ (by decide) (by decide) (by simp [ld,updApp];omega),
    run_frmL 41 N [7] _ (by decide) (by decide) (by simp [ld,updApp,clrL,Function.update_apply,GGM.length_encodeTuple'];omega)]
  simp [clrL,ld,updApp,Function.update_apply]

theorem open_law (N : ℕ) (pp k c z : List Bool) (h : 8*(pp.length+k.length+c.length+z.length+4) ≤ N) :
    (openM N).run (encodeTuple [pp,k,encodeTuple [z,c]]) = PMF.pure (encodeTuple [pp,k,c,z]) := by
  rw [openM,run_parseM _ (by unfold Reserved;decide) _ (flags N).2.2.2.2.1 (flags N).2.2.2.2.2 _ _ _ rfl
    (by simp [GGM.length_encodeTuple'];omega) (by simp [GGM.length_encodeTuple'];omega),openRoute,run_seq,run_seq]
  rw [run_rdN (o := (12:Fin 42)) (x := 11) (d := 39) (by decide) (by decide) (by decide) z (encodeTuple [c]) N _
    (by simp [ld,updApp,encodeTuple_cons]) (by simp [ld,updApp]) (by omega),
    run_rdN (o := (13:Fin 42)) (x := 11) (d := 39) (by decide) (by decide) (by decide) c [] N _
    (by simp [encodeTuple_cons,encodeTuple_nil]) (by simp [ld,updApp]) (by omega)]
  rw [run_frmL 41 N [9,10,13,12] _ (by decide) (by decide) (by simp [ld,updApp,Function.update_apply];omega)]
  simp [ld,updApp,Function.update_apply]

def budget (N v : ℕ) := KM*(100*N+5*v+100)^2

theorem costs (N v : ℕ) : (draw N v).cost ≤ budget N v ∧ (sealM N).cost ≤ budget N v ∧
    (openM N).cost ≤ budget N v := by
  refine ⟨(cost_parseCM_le _ _ (flags N).1 _ _).trans ?_,(cost_parseM_le _ (flags N).2.2.1 _ _).trans ?_,
    (cost_parseM_le _ (flags N).2.2.2.2.1 _ _).trans ?_⟩
  all_goals
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [drawRoute,sealRoute,openRoute,pcount,pcount_rdN,pcount_frmL]
    omega

theorem det_open (N : ℕ) : (openM N).Deterministic := by
  apply Kit.deterministic_machineC (.prog _) _ 0 41 _
  exact Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,(flags ..).2.2.2.2.2⟩

end Foundations.RandomNonceWire
