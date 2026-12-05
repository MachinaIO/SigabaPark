import Definitions.Def_Foundations_Impl_DDHOT_Reduction

open SigabaNeo Cslib Foundations Foundations.DDHOT NumberKit

theorem solution (P : DLog.ZpParams) (secBits t : ℕ) (I : Impl OT.sig)
    (hv : P.Valid) (h : Laws P secBits t I)
    (hbits : 2 ^ (secBits + 2) * P.q^2 ≤ 2^(2*t)) :
    OT.ReceiverPrivate (params secBits t) I := by
  have hp := hv.2.1.pos
  letI : NeZero P.q := ⟨hp.ne'⟩
  intro m n hm hn A
  change m.length = 1 at hm
  change n.length = 1 at hn
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hm
  obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp hn
  let view := fun (σ : Bool) (a : ZMod P.q) (s : List Bool) =>
    encodeTuple [[i],[j],s,request P (pair P σ (scalar P (s.take t)) a)]
  let K := fun (σ : Bool) (a : ℕ) =>
    ((uniformWord (2*t)).map (view σ a)).bind A.run
  let ideal := fun σ => (((uniformZ P.q).bind (K σ)) [true]).toReal
  have actual (σ : Bool) : A.acceptProb (OT.senderView (params secBits t) I [i] [j] σ) =
      (((expSampler P.q t).bind (K σ)) [true]).toReal := by
    rw [Machine.acceptProb, (views_eq P secBits t I h σ i j).1]
    congr 2
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_apply, K]
    rw [PMF.bind_comm]
    let f := fun a : ℕ => (uniformWord (2*t)).bind fun s => A.run (view σ a s)
    change (uniformWord t).bind (fun r => (uniformWord (2*t)).bind
      (fun s => A.run (view σ (scalar P r) s))) = (expSampler P.q t).bind f
    have e (r : List Bool) : scalar P r = ((Lattices.Algo.val r % P.q : ℕ) : ZMod P.q) := by
      rw [scalar_val, ZMod.natCast_mod]
    simp_rw [e]
    calc
      _ = ((uniformWord t).map (fun r => Lattices.Algo.val r % P.q)).bind f := by
        rw [PMF.bind_map]; rfl
      _ = _ := by rw [show (uniformWord t).map (fun r => Lattices.Algo.val r % P.q) =
          expSampler P.q t by simpa [PMF.map_id, uniformWord] using DHM.DHImpl.map_coins t P.q id]
  have hi : ideal false = ideal true := by
    unfold ideal K
    simp only [PMF.bind_map, Function.comp_apply]
    rw [PMF.bind_comm, PMF.bind_comm (uniformZ P.q)]
    congr 2
    apply congrArg
    funext s
    let F := fun w => A.run (encodeTuple [[i],[j],s,w])
    have step (σ : Bool) : (uniformZ P.q).bind (fun a => A.run (view σ a s)) =
        ((Probability.PMF.uniformOfFintype (ZMod P.q)).map (fun a =>
          request P (pair P σ (scalar P (s.take t)) a))).bind F := by
      rw [← uniform_cast P.q]
      simp [PMF.bind_map, PMF.map_comp, Function.comp_def, view, F]
    simp only [Function.comp_apply]
    rw [step, step, uniform_request_eq]
  let ε := (P.q : ℝ) / 2^t
  have bound (σ : Bool) :
      |A.acceptProb (OT.senderView (params secBits t) I [i] [j] σ) - ideal σ| ≤ ε := by
    have e := ElGamal.close_of_le (ElGamal.one_le_c₀ P.q t) (expSampler_le hp t) (K σ)
      ({[true]} : Set (List Bool))
    simpa [actual, ideal, PMF.toOuterMeasure_apply_singleton, ε] using e
  have dist := abs_sub_le (A.acceptProb (OT.senderView (params secBits t) I [i] [j] false))
    (ideal true) (A.acceptProb (OT.senderView (params secBits t) I [i] [j] true))
  rw [abs_sub_comm (ideal true), ← hi] at dist
  have d0 := bound false
  have d1 := bound true
  rw [← hi] at d1
  have hd := dist.trans (add_le_add d0 d1)
  have hs := mul_self_le_mul_self (abs_nonneg _) hd
  rw [← sq, sq_abs, ← sq] at hs
  have hb : (2:ℝ)^(secBits+2) * (P.q:ℝ)^2 ≤ 2^(2*t) := by exact_mod_cast hbits
  have hc : (2:ℝ)^secBits * (ε + ε)^2 ≤ 1 := by
    dsimp [ε]
    rw [pow_add, mul_comm 2 t, pow_mul] at hb
    field_simp
    nlinarith
  change (2:ℝ)^secBits * _^2 ≤ A.cost
  exact ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hc).trans (by exact_mod_cast A.one_le_cost)
