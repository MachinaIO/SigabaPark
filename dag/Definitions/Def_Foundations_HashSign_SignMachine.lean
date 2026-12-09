import Definitions.Def_Foundations_HashSign_Glue

/-!
# Hash-and-sign: the machine of `S'`

Boneh–Shoup (v0.6), Section 13.2, (13.1): `S'((Λ, sk), m) := S(sk, H(Λ, m))`. For **any**
signature implementation `s` and **any** hash implementation `hI`, the machine

  `signM = A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨S⟩ ⨟ Z`

(`Machine.andThenLin`; `⟨M⟩ = Carry.onFirst M nn`; the glue of `Def_Foundations_HashSign_Glue`)
runs on `encodeTuple [pw', encodeTuple [Λ, sk], m]`:

* `A` outputs `frame (encodeTuple [pwH, Λ, m]) ++ frame sk`;
* `⟨H⟩` runs `H` on its input, `sk` carried along;
* `K` (encrypt-then-MAC's glue, with the parameters of `S`) outputs
  `frame (encodeTuple [pwS, sk, h]) ++ frame h`, `h = dec1 w_H`;
* `⟨S⟩` runs `S`, `h` carried along;
* `Z` outputs `frame σ`, `σ = dec1 w_S`.

`run_signM` is its output law and `law_sign` the law `HashSign.signLaw` of `S'` on the keys
`G'` may output (`Λ` from `P` and `sk` from `G` are at most the clocks of `P` and `G` long:
`len_setup_le`, `len_sk_le`) and the messages of `M'`. `cost_signM`: the cost is at most
`KE · X^16` with `X = Nb + Signature.cost s + CRHash.cost hI` (`ElG.chainCost`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignM

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM

/-! ### Words and bounds -/

section Params

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig)

/-- The parameters word of `S'`. -/
def pwP : List Bool := Signature.paramsWord (HashSign.params secBits pH)
/-- The parameters word of `S`. -/
def pwS : List Bool := Signature.paramsWord pS
/-- The parameters word of `H`. -/
def pwH : List Bool := CRHash.paramsWord pH

/-- The bound on the variable-length words the glue handles. -/
def Nb : ℕ :=
  2 * ((pwP secBits pH).length + (pwS pS).length + (pwH pH).length +
    (encFinset pH.msgLens).length +
    (s.machine Signature.Alg.keyGen).time + (s.machine Signature.Alg.sign).time +
    (s.machine Signature.Alg.verify).time + (hI.machine CRHash.Alg.setup).time +
    (hI.machine CRHash.Alg.hash).time) + 10

/-- The bound on the words passed between the stages. -/
def nn : ℕ := 8 * Nb secBits pS pH s hI

end Params

/-- A system parameter of `P` is at most the clock of `P` long. -/
theorem len_setup_le (pH : CRHash.Params) (hI : Impl CRHash.sig) {Λ : List Bool}
    (hΛ : Λ ∈ (CRHash.setup pH hI).support) : Λ.length ≤ (hI.machine CRHash.Alg.setup).time := by
  have hlen : (CRHash.sig CRHash.Alg.setup).outputs.length = 1 := by decide
  simp only [CRHash.setup, out1, Impl.run, PMF.map_comp, PMF.mem_support_map_iff, hlen] at hΛ
  obtain ⟨w, hw, rfl⟩ := hΛ
  exact (EtM.length_decode_le w).trans (EtM.length_run_le _ _ _ hw)

/-- The second decoded output of a word is no longer than the word. -/
theorem length_decode2_le (w : List Bool) : ((decodeTuple 2 w).getD 1 []).length ≤ w.length := by
  unfold decodeTuple
  split_ifs with h
  · obtain ⟨hl, he⟩ := Classical.choose_spec h
    match hx : Classical.choose h, hl with
    | [a, b], _ =>
      rw [hx] at he
      rw [← he, Prog.encodeTuple_cons, Prog.encodeTuple_cons]
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.length_append,
        Prog.length_frame]
      omega
  · simp

/-- The keys of `G` are at most the clock of `G` long. -/
theorem len_keys_le (pS : Signature.Params) (s : Impl Signature.sig) {k : List Bool × List Bool}
    (hk : k ∈ (Signature.keyGen pS s).support) :
    k.1.length ≤ (s.machine Signature.Alg.keyGen).time ∧
      k.2.length ≤ (s.machine Signature.Alg.keyGen).time := by
  have hlen : (Signature.sig Signature.Alg.keyGen).outputs.length = 2 := by decide
  simp only [Signature.keyGen, out2, Impl.run, PMF.map_comp, PMF.mem_support_map_iff, hlen] at hk
  obtain ⟨w, hw, rfl⟩ := hk
  have ht := EtM.length_run_le _ _ _ hw
  refine ⟨?_, (length_decode2_le w).trans ht⟩
  show ((decodeTuple 2 w).getD 0 []).length ≤ _
  unfold decodeTuple
  split_ifs with h
  · obtain ⟨hl, he⟩ := Classical.choose_spec h
    match hx : Classical.choose h, hl with
    | [a, b], _ =>
      rw [hx] at he
      have : a.length ≤ w.length := by
        rw [← he, Prog.encodeTuple_cons, List.length_append, Prog.length_frame]; omega
      simpa using this.trans ht
  · simp

/-! ### The machine of `S'` -/

section SignMachine

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig)

/-- `A`: split the key and prepare the input of `H`. -/
noncomputable def machA : Machine :=
  machB 0 (setupA (Nb secBits pS pH s hI)) coreT
    (postA (pwH pH) (Nb secBits pS pH s hI) (nn secBits pS pH s hI)) (nn secBits pS pH s hI)

/-- `K`: the glue between `H` and `S`. -/
noncomputable def machK : Machine :=
  machB 0 (EtMM.setupKE (Nb secBits pS pH s hI)) coreT
    (EtMM.postKE (pwS pS) (Nb secBits pS pH s hI) (nn secBits pS pH s hI)) (nn secBits pS pH s hI)

/-- `Z`: the output glue. -/
noncomputable def machZ : Machine :=
  machB 0 (setupZ (Nb secBits pS pH s hI)) coreT (postZ (Nb secBits pS pH s hI))
    (nn secBits pS pH s hI)

/-- **`S'`**: `A`, `H` with `sk` carried along, `K`, `S` with `h` carried along, `Z`. -/
noncomputable def signM : Machine :=
  (machA secBits pS pH s hI).andThenLin
    ((Carry.onFirst (hI.machine CRHash.Alg.hash) (nn secBits pS pH s hI)).andThenLin
      ((machK secBits pS pH s hI).andThenLin
        ((Carry.onFirst (s.machine Signature.Alg.sign) (nn secBits pS pH s hI)).andThenLin
          (machZ secBits pS pH s hI))))

variable {secBits pS pH s hI}

theorem len_pwP_le : (pwP secBits pH).length ≤ Nb secBits pS pH s hI := by
  simp only [Nb]; omega
theorem len_pwS_le : (pwS pS).length ≤ Nb secBits pS pH s hI := by
  simp only [Nb]; omega
theorem len_pwH_le : (pwH pH).length ≤ Nb secBits pS pH s hI := by
  simp only [Nb]; omega

/-- **The output law of `S'`** on `encodeTuple [pw', encodeTuple [Λ, sk], m]`. -/
theorem run_signM (Λ sk m : List Bool) (hΛ : Λ.length ≤ (hI.machine CRHash.Alg.setup).time)
    (hsk : sk.length ≤ (s.machine Signature.Alg.keyGen).time) (hm : CRHash.IsMsg pH m) :
    (signM secBits pS pH s hI).run (encodeTuple [pwP secBits pH, encodeTuple [Λ, sk], m]) =
      ((hI.machine CRHash.Alg.hash).run (encodeTuple [pwH pH, Λ, m])).bind fun wh =>
        ((s.machine Signature.Alg.sign).run
          (encodeTuple [pwS pS, sk, StreamCipher.dec1 wh])).map
            fun ws => MultiTapeTM.frame (StreamCipher.dec1 ws) := by
  set N := Nb secBits pS pH s hI with hN
  set n := nn secBits pS pH s hI with hn
  have hn8 : n = 8 * N := rfl
  have hNdef : N = 2 * ((pwP secBits pH).length + (pwS pS).length + (pwH pH).length +
      (encFinset pH.msgLens).length +
      (s.machine Signature.Alg.keyGen).time + (s.machine Signature.Alg.sign).time +
      (s.machine Signature.Alg.verify).time + (hI.machine CRHash.Alg.setup).time +
      (hI.machine CRHash.Alg.hash).time) + 10 := rfl
  have hmL : m.length ≤ (encFinset pH.msgLens).length := le_length_encFinset hm
  have hx : (encodeTuple [pwP secBits pH, encodeTuple [Λ, sk], m]).length ≤ n + 1 := by
    rw [len_tuple3, len_tuple2]; omega
  rw [signM, Machine.run_andThenLin, machA, run_machB_zero (shapeA _ _ _) n _ hx,
    out_A (pwH pH) _ Λ sk m [] N n (by omega) (by rw [len_tuple2]; omega) (by omega) (by omega)
      (by omega) (by rw [len_tuple3]; omega), PMF.pure_bind]
  set Hin := encodeTuple [pwH pH, Λ, m] with hHin
  have hHl : Hin.length ≤ N := by rw [hHin, len_tuple3]; omega
  rw [Machine.run_andThenLin, Carry.run_onFirst _ n Hin _ (by
      rw [List.length_append, Prog.length_frame, Prog.length_frame]; omega), PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro wh hwh
  have hwl := length_le_time_of_mem _ _ _ hwh
  have hdl := length_dec1_le wh
  simp only [Function.comp_apply]
  set Sin := encodeTuple [pwS pS, sk, StreamCipher.dec1 wh] with hSin
  have hSl : Sin.length ≤ N := by rw [hSin, len_tuple3]; omega
  rw [Machine.run_andThenLin, machK, run_machB_zero (EtMM.shapeKE _ _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    EtMM.out_KE _ wh sk _ N n (by omega) (by omega) (le_trans hSl (by omega)), PMF.pure_bind,
    Machine.run_andThenLin, Carry.run_onFirst _ n Sin _ (by
      rw [List.length_append, Prog.length_frame, Prog.length_frame]; omega),
    PMF.bind_map, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro ws hws
  have hsl := length_le_time_of_mem _ _ _ hws
  simp only [Function.comp_apply]
  rw [machZ, run_machB_zero (shapeZ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_Z ws _ [] N (by omega)]

/-- **The law of `S'`**, for a machine run as `signM` (`HashSign.signLaw`): on the keys `G'` may
output and the messages of `M'`. -/
theorem law_sign (Λ sk m : List Bool) (hΛ : Λ.length ≤ (hI.machine CRHash.Alg.setup).time)
    (hsk : sk.length ≤ (s.machine Signature.Alg.keyGen).time) (hm : CRHash.IsMsg pH m) :
    ((signM secBits pS pH s hI).run
        (encodeTuple (pwP secBits pH :: [encodeTuple [Λ, sk], m]))).map StreamCipher.dec1 =
      HashSign.signLaw pS pH s hI Λ sk m := by
  rw [run_signM Λ sk m hΛ hsk hm, PMF.map_bind, HashSign.signLaw, CRHash.hash,
    Glue.out1_eq_map _ _ (by decide), PMF.bind_map]
  congr 1
  funext wh
  rw [Function.comp_apply, Signature.sign, Glue.out1_eq_map _ _ (by decide), PMF.map_comp]
  congr 1
  funext ws
  simp [dec1_frame, pwS, pwH]

end SignMachine

end Foundations.HashSignM
