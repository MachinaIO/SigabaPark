import Definitions.Def_Foundations_Cascade_Loop
import Definitions.Def_Foundations_HashSign_Uniform

/-! # Uniform cost and correctness of the PRF cascade machine

Both loop programs have fixed transition tables. Their clock bounds vary with
the input bound. The loading program also contains the base PRF parameter word,
whose length is linear in the numerical parameters. -/

set_option maxHeartbeats 4000000

namespace Foundations.Cascade.Tape

open SigabaNeo SigabaNeo.Tape Cslib Turing Foundations.MerkleDamgard.MDL Foundations.HashSignU

theorem cost_machine_uniform : ∃ C e : ℕ, ∀ pw B ell (M : Machine) (Z : ℕ),
    1 ≤ Z → pw.length ≤ Z → B ≤ Z → ell ≤ Z → M.cost ≤ Z →
    (machine pw B ell M).cost ≤ C * Z^e := by
  obtain ⟨a,b,hr⟩ := p2_roundP
  obtain ⟨a',b',hq⟩ := p2_qProg
  let R₀ := XProg.toMachineT roundP 0 9 0
  let Q₀ := XProg.toMachineT qProg 0 9 0
  have big (p q r s u v : ℕ) : ∃ ρ : ℕ, 17 ≤ ρ ∧ p ≤ ρ ∧ q ≤ ρ ∧ r ≤ ρ ∧ s ≤ ρ ∧ u ≤ ρ ∧ v ≤ ρ :=
    ⟨17+p+q+r+s+u+v, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨ρ,h17,hrs,hqs,hrd,hqd,hA,hA'⟩ := big R₀.states Q₀.states R₀.descLen Q₀.descLen
    (a+2*b+4) (a'+2*b'+4)
  apply Exists.intro; apply Exists.intro
  intro pw B ell M Z hZ hpw hB hell hM
  let X := (B+2*M.time+2)^2
  have hx : 1 ≤ X := by exact Nat.one_le_pow _ _ (by omega)
  have hqr : B+1 ≤ B+2*M.time+2 := by omega
  have hqx : (B+1)^2 ≤ X := Nat.pow_le_pow_left hqr 2
  have ht : (roundM B M).time ≤ ρ*X := by
    apply (time_toMachineT_le hr 0 9 (B+2*M.time+1)).trans
    exact Nat.mul_le_mul_right X hA
  have ht' : (finalM B).time ≤ ρ*X :=
    (time_toMachineT_le hq 0 9 B).trans (Nat.mul_le_mul hA' hqx)
  have hxB : B ≤ ρ*X := by
    calc B ≤ (B+1)^2 := by nlinarith
         _ ≤ X := hqx
         _ ≤ ρ*X := Nat.le_mul_of_pos_left _ (by omega)
  have lc := loopC_le (roundM B M) (finalM B) B (ell+1) ρ X hx ht ht' hxB
    h17 h17 ((states_toMachineT' ..).le.trans hrs) ((states_toMachineT' ..).le.trans hqs)
    ((descLen_toMachineT ..).le.trans hrd) ((descLen_toMachineT ..).le.trans hqd)
  apply (Machine.cost_andThenLin_le_mul _ _).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ (cost_loadM pw B))
    ((MLoop.cost_loopMachine_le_pow M _ _ B (ell+1)).trans (Nat.mul_le_mul_right _ lc))).trans
  have h1 := hpw.trans (pv (Z := Z))
  have h2 := hB.trans (pv (Z := Z))
  have h3 := hell.trans (pv (Z := Z))
  have h4 := hM.trans (pv (Z := Z))
  have h5 := (MLoop.time_le_cost M).trans h4
  unfold LC X
  repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
    with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)

def baseP (s κ n : ℕ) := NMAC.prfP s κ n

def baseW (s κ n : ℕ) := PRF.paramsWord (baseP s κ n)

def tagW (s' κ n ell : ℕ) := PrefixFreePRF.paramsWord (NMAC.cascadeParams (baseP 0 κ n) ell s')

theorem raw_prf (s κ n : ℕ) (f : Impl PRF.sig) (F : List Bool → List Bool → List Bool)
    (hc : NMAC.Computes (baseP s κ n) f F) (hw : PRF.WellFormed (baseP s κ n) f) (hp : 0 < κ)
    (t a : List Bool) (ht : t.length = κ) (ha : a.length = n) :
    ∀ w ∈ ((f.machine PRF.Alg.eval).run (encodeTuple [baseW s κ n,t,a])).support,
      w = MultiTapeTM.frame (F t a) := by
  intro w h
  have he := hc t a ht ha
  rw [show PRF.eval (baseP s κ n) f t a = _ from Glue.out1_eq_map f PRF.Alg.eval rfl _ _] at he
  have hm : StreamCipher.dec1 w ∈ (PMF.pure (F t a)).support := by
    rw [← he]; exact (PMF.mem_support_map_iff ..).mpr ⟨w,h,rfl⟩
  rw [PMF.mem_support_pure_iff] at hm
  exact eq_frame_of_decode w _ hm (fun hz => by
    have hl := NMAC.length_of_computes _ _ _ hc hw rfl t a ht ha
    change (F t a).length = κ at hl
    rw [hz] at hl; simp at hl; omega)

noncomputable def wrap (M : Machine) (h : M.Deterministic) : Impl PRF.sig where
  machine _ := M
  deterministic _ _ := h

theorem wrap_eval (M : Machine) (h : M.Deterministic) (pw k x : List Bool) :
    PRF.evalWith (wrap M h) pw k x = (M.run (encodeTuple [pw,k,x])).map StreamCipher.dec1 :=
  Glue.out1_eq_map _ PRF.Alg.eval rfl _ _

theorem exists_uniform : ∃ C e : ℕ, ∀ (κ n ell s s' : ℕ) (f : Impl PRF.sig)
    (F : List Bool → List Bool → List Bool), NMAC.Computes (baseP s κ n) f F →
    PRF.WellFormed (baseP s κ n) f →
    ∃ impl : Impl PRF.sig, NMAC.IsCascade (baseP s κ n) ell s' F impl ∧
      PRF.cost impl ≤ C*((s+s'+κ+n+ell+1)*PRF.cost f)^e := by
  obtain ⟨C,e,hcost⟩ := cost_machine_uniform
  have aux : ∃ A d : ℕ, ∀ (s s' κ n ell : ℕ) (f : Impl PRF.sig),
      let pw := baseW s κ n
      let tag := tagW s' κ n ell
      let B := bound pw tag κ n ell
      let M := f.machine PRF.Alg.eval
      pw.length + B + ell + M.cost + 1 ≤ A*((s+s'+κ+n+ell+1)*PRF.cost f)^d := by
    apply Exists.intro; apply Exists.intro
    intro s s' κ n ell f
    dsimp only
    set Z := (s+s'+κ+n+ell+1)*PRF.cost f
    have hc : 1 ≤ PRF.cost f := (f.machine PRF.Alg.eval).one_le_cost
    have hS : s+s'+κ+n+ell+1 ≤ Z := Nat.le_mul_of_pos_right _ hc
    have hM : (f.machine PRF.Alg.eval).cost ≤ Z := Nat.le_mul_of_pos_left _ (by omega)
    have hZ : 1 ≤ Z := by omega
    have ep : (baseW s κ n).length = 2*s+4*κ+2*n+4 := by
      simp [baseW, baseP, NMAC.prfP, PRF.paramsWord, length_encodeTuple, unary]; omega
    have et : (tagW s' κ n ell).length = 2*s'+4*κ+2*n+2*ell+5 := by
      simp [tagW, NMAC.cascadeParams, baseP, NMAC.prfP, PrefixFreePRF.paramsWord, length_encodeTuple, unary]; omega
    have h1 := hM.trans (pv (Z := Z))
    have h2 : κ ≤ 1*Z^1 := by simp; omega
    have h3 : n ≤ 1*Z^1 := by simp; omega
    have h4 : ell ≤ 1*Z^1 := by simp; omega
    have h5 : s ≤ 1*Z^1 := by simp; omega
    have h6 : s' ≤ 1*Z^1 := by simp; omega
    unfold bound
    rw [ep, et]
    repeat' (first | with_reducible assumption | with_reducible apply pb_pow |
      with_reducible apply pb_mul | with_reducible apply pb_add hZ | exact pc _)
  obtain ⟨A,d,hA⟩ := aux
  refine ⟨C*A^e+1,d*e+1,?_⟩
  intro κ n ell s s' f F hc hw
  let M := f.machine PRF.Alg.eval
  let pw := baseW s κ n
  let tag := tagW s' κ n ell
  let B := bound pw tag κ n ell
  let Z := (s+s'+κ+n+ell+1)*PRF.cost f
  have hF := NMAC.length_of_computes _ _ _ hc hw rfl
  have hc1 := M.one_le_cost
  have hM : M.cost ≤ Z := Nat.le_mul_of_pos_left _ (by omega)
  have hZ : 1 ≤ Z := by omega
  by_cases hp : 0 < κ
  · let m := machine pw B ell M
    let det := det_machine pw B ell M (f.deterministic PRF.Alg.eval rfl)
    refine ⟨wrap m det, ?_, ?_⟩
    · intro t xs ht hs
      change PRF.evalWith _ tag t (encodeTuple xs) = _
      rw [wrap_eval, show m.run _ = _ from run_machine pw tag κ n ell M F hF
        (raw_prf s κ n f F hc hw hp) t xs ht hs.1 hs.2,
        PMF.pure_map, ← Prog.encodeTuple_single, PRFMAC.dec1_encodeTuple_single]
    · let W := pw.length+B+ell+M.cost+1
      have h := hcost pw B ell M W (by dsimp [W]; omega) (by dsimp [W]; omega)
        (by dsimp [W]; omega) (by dsimp [W]; omega) (by dsimp [W]; omega)
      have hW : W ≤ A*Z^d := hA s s' κ n ell f
      apply (h.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hW e))).trans
      rw [mul_pow, ← pow_mul, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hZ (by omega))
  · let m := StreamCipher.zeroMachine M
    have hd : m.Deterministic := f.deterministic PRF.Alg.eval rfl
    refine ⟨wrap m hd, ?_, ?_⟩
    · intro t xs ht hs
      have hl := NMAC.length_cascade F κ n hF xs t ht hs.2
      have hz := List.length_eq_zero_iff.mp (show (NMAC.cascade F t xs).length = 0 by omega)
      change PRF.evalWith _ tag t (encodeTuple xs) = _
      rw [wrap_eval, hz, StreamCipher.run_zeroMachine, PMF.pure_map]
      simp [StreamCipher.dec1, StreamCipher.decodeTuple_one_nil]
    · have hm : m.cost ≤ M.cost := by change 0 + M.descLen ≤ M.time+M.descLen; omega
      exact (hm.trans hM).trans ((Nat.le_self_pow (by omega : d*e+1 ≠ 0) Z).trans
        (Nat.le_mul_of_pos_left _ (by omega)))

end Foundations.Cascade.Tape
