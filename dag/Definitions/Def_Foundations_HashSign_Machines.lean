import Definitions.Def_Foundations_HashSign_SignMachine
import Definitions.Def_Foundations_HashSign_VerGlue
import Definitions.Def_Foundations_HashSign_GenGlue

/-!
# Hash-and-sign as explicit machines

Boneh–Shoup (v0.6), Section 13.2, (13.1). For **any** signature implementation `s` and **any**
hash implementation `hI`, this file builds the implementation `impl` of `Foundations.Signature`
at `HashSign.params λ pH` with the machines

* `G' = A ⨟ ⟨P⟩ ⨟ K ⨟ ⟨G⟩ ⨟ Z` (`genM`): `A` outputs the inputs of `P` and `G`, `K` swaps,
  `Z` parses the output of `G` as `(pk, sk)` and outputs `((Λ, pk), (Λ, sk))` (`run_genM`);
* `S' = A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨S⟩ ⨟ Z` (`signM`, `Def_Foundations_HashSign_SignMachine`);
* `V' = A ⨟ ⟨H⟩ ⨟ K ⨟ ⟨V⟩ ⨟ Z` (`verM`): `A` splits the key, prepares the input of `H` and raises
  the flag `|σ| ≤ sigCap s` (`σ` is cleared otherwise); `K` prepares the input of `V`; `Z`
  outputs `V`'s verdict if the flag is raised and the empty word (reject) otherwise
  (`run_verM`),

(`⟨M⟩ = Carry.onFirst M nn` runs a sub-machine on the first frame and carries the rest along), and
proves that its algorithms have the laws `HashSign.IsHashSignImpl` (`isHashSignImpl`). `V'` is
deterministic (`deterministic_verM`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Foundations.HashSignM

open SigabaNeo SigabaNeo.Tape Cslib Turing
open SigabaNeo.Tape.Prog
open Foundations.ElGamalM Foundations.ElGamalM.ElG
open NumberKit SchnorrM SchnorrM.SchnorrImpl DHM

section Machines

variable (secBits : ℕ) (pS : Signature.Params) (pH : CRHash.Params) (s : Impl Signature.sig)
  (hI : Impl CRHash.sig)

/-! ### The machine of `V'` -/

/-- `A` of `V'`. -/
noncomputable def machAV : Machine :=
  machB 0 (setupAV (Nb secBits pS pH s hI) (HashSign.sigCap s)) coreT
    (postAV (pwH pH) (Nb secBits pS pH s hI) (nn secBits pS pH s hI)) (nn secBits pS pH s hI)

/-- `K` of `V'`. -/
noncomputable def machKV : Machine :=
  machB 0 (setupKV (Nb secBits pS pH s hI)) coreT
    (postKV (pwS pS) (Nb secBits pS pH s hI) (nn secBits pS pH s hI)) (nn secBits pS pH s hI)

/-- `Z` of `V'`. -/
noncomputable def machZV : Machine :=
  machB 0 (setupZV (Nb secBits pS pH s hI)) coreT (postZV (Nb secBits pS pH s hI))
    (nn secBits pS pH s hI)

/-- **`V'`**: `A`, `H` with `(pk, σ, F)` carried along, `K`, `V` with `F` carried along, `Z`. -/
noncomputable def verM : Machine :=
  (machAV secBits pS pH s hI).andThenLin
    ((Carry.onFirst (hI.machine CRHash.Alg.hash) (nn secBits pS pH s hI)).andThenLin
      ((machKV secBits pS pH s hI).andThenLin
        ((Carry.onFirst (s.machine Signature.Alg.verify) (nn secBits pS pH s hI)).andThenLin
          (machZV secBits pS pH s hI))))

/-! ### The machine of `G'` -/

/-- `A` of `G'`: the constant inputs of `P` and `G`. -/
noncomputable def machAG : Machine :=
  machB 0 (Prog.nop (0 : Fin 42)) coreT
    (postAG (MultiTapeTM.frame (MultiTapeTM.frame (pwH pH)) ++
      MultiTapeTM.frame (MultiTapeTM.frame (pwS pS)))) (nn secBits pS pH s hI)

/-- `K` of `G'`. -/
noncomputable def machKG : Machine :=
  machB 0 (setupZ (Nb secBits pS pH s hI)) coreT
    (postKG (Nb secBits pS pH s hI) (nn secBits pS pH s hI)) (nn secBits pS pH s hI)

/-- `Z` of `G'`. -/
noncomputable def machZG : Machine :=
  machB 0 (setupZG (Nb secBits pS pH s hI)) coreT
    (postZG (Nb secBits pS pH s hI) (nn secBits pS pH s hI)) (nn secBits pS pH s hI)

/-- **`G'`**: `A`, `P` with the input of `G` carried along, `K`, `G` with `Λ` carried along,
`Z`. -/
noncomputable def genM : Machine :=
  (machAG secBits pS pH s hI).andThenLin
    ((Carry.onFirst (hI.machine CRHash.Alg.setup) (nn secBits pS pH s hI)).andThenLin
      ((machKG secBits pS pH s hI).andThenLin
        ((Carry.onFirst (s.machine Signature.Alg.keyGen) (nn secBits pS pH s hI)).andThenLin
          (machZG secBits pS pH s hI))))

theorem deterministic_verM : (verM secBits pS pH s hI).Deterministic := by
  have hA := deterministic_machB (shapeAV (pwH pH) (Nb secBits pS pH s hI)
    (nn secBits pS pH s hI) (HashSign.sigCap s)) (nn secBits pS pH s hI)
  have hK := deterministic_machB (shapeKV (pwS pS) (Nb secBits pS pH s hI)
    (nn secBits pS pH s hI)) (nn secBits pS pH s hI)
  have hZ := deterministic_machB (shapeZV (Nb secBits pS pH s hI)) (nn secBits pS pH s hI)
  exact Carry.deterministic_andThenLin _ _ hA (Carry.deterministic_andThenLin _ _
    (Carry.deterministic_onFirst _ (hI.deterministic CRHash.Alg.hash rfl) _)
    (Carry.deterministic_andThenLin _ _ hK (Carry.deterministic_andThenLin _ _
      (Carry.deterministic_onFirst _ (s.deterministic Signature.Alg.verify (by decide)) _) hZ)))

/-- **The hash-and-sign implementation** built from `s` and `hI`. -/
noncomputable def impl : Impl Signature.sig where
  machine a := if a = Signature.Alg.keyGen then genM secBits pS pH s hI
    else if a = Signature.Alg.sign then signM secBits pS pH s hI else verM secBits pS pH s hI
  deterministic a ha := by
    by_cases h0 : a = Signature.Alg.keyGen
    · subst h0; exact absurd ha (by decide)
    · by_cases h1 : a = Signature.Alg.sign
      · subst h1; exact absurd ha (by decide)
      · simp only [h0, h1, if_false]
        exact deterministic_verM secBits pS pH s hI

theorem machine_keyGen :
    (impl secBits pS pH s hI).machine Signature.Alg.keyGen = genM secBits pS pH s hI := by
  simp [impl]

theorem machine_sign :
    (impl secBits pS pH s hI).machine Signature.Alg.sign = signM secBits pS pH s hI := by
  simp [impl, Signature.Alg.keyGen, Signature.Alg.sign]

theorem machine_verify :
    (impl secBits pS pH s hI).machine Signature.Alg.verify = verM secBits pS pH s hI := by
  simp [impl, Signature.Alg.keyGen, Signature.Alg.sign, Signature.Alg.verify]

end Machines

/-! ### The output laws -/

section Laws

variable {secBits : ℕ} {pS : Signature.Params} {pH : CRHash.Params} {s : Impl Signature.sig}
  {hI : Impl CRHash.sig}

theorem Nb_def : Nb secBits pS pH s hI = 2 * ((pwP secBits pH).length + (pwS pS).length +
    (pwH pH).length + (encFinset pH.msgLens).length +
    (s.machine Signature.Alg.keyGen).time + (s.machine Signature.Alg.sign).time +
    (s.machine Signature.Alg.verify).time + (hI.machine CRHash.Alg.setup).time +
    (hI.machine CRHash.Alg.hash).time) + 10 := rfl

/-- **The output law of `V'`** on `encodeTuple [pw', encodeTuple [Λ, pk], m, σ]`. -/
theorem run_verM (Λ pk m σ : List Bool) (hΛ : Λ.length ≤ (hI.machine CRHash.Alg.setup).time)
    (hpk : pk.length ≤ (s.machine Signature.Alg.keyGen).time) (hm : CRHash.IsMsg pH m) :
    (verM secBits pS pH s hI).run (encodeTuple [pwP secBits pH, encodeTuple [Λ, pk], m, σ]) =
      ((hI.machine CRHash.Alg.hash).run (encodeTuple [pwH pH, Λ, m])).bind fun wh =>
        ((s.machine Signature.Alg.verify).run (encodeTuple [pwS pS, pk, StreamCipher.dec1 wh,
          if σ.length ≤ HashSign.sigCap s then σ else []])).map fun wv =>
            MultiTapeTM.frame (if σ.length ≤ HashSign.sigCap s then StreamCipher.dec1 wv
              else []) := by
  set N := Nb secBits pS pH s hI with hN
  set n := nn secBits pS pH s hI with hn
  have hn8 : n = 8 * N := rfl
  have hNdef := Nb_def (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  rw [← hN] at hNdef
  set cap := HashSign.sigCap s with hcap
  have hcapN : 2 * cap + 2 ≤ N := by rw [hcap, HashSign.sigCap]; omega
  have hmL : m.length ≤ (encFinset pH.msgLens).length := le_length_encFinset hm
  set σ' := if σ.length ≤ cap then σ else [] with hσ'
  have hσ'l : σ'.length < N := by
    rw [hσ']
    split_ifs with h
    · omega
    · simp only [List.length_nil]; omega
  set pre := MultiTapeTM.frame (pwP secBits pH) ++ MultiTapeTM.frame (encodeTuple [Λ, pk]) ++
    MultiTapeTM.frame m with hpre
  have hx : encodeTuple [pwP secBits pH, encodeTuple [Λ, pk], m, σ] =
      pre ++ (MultiTapeTM.frame σ ++ []) := by
    simp [hpre, Prog.encodeTuple_cons, Prog.encodeTuple_nil, List.append_assoc]
  have hprel : pre.length + 2 * cap + 2 ≤ n + 1 := by
    simp only [hpre, List.length_append, Prog.length_frame, len_tuple2]; omega
  set R := (MultiTapeTM.frame σ ++ []).take (n + 1 - pre.length) with hR
  have htake : (encodeTuple [pwP secBits pH, encodeTuple [Λ, pk], m, σ]).take (n + 1) =
      pre ++ R := by
    rw [hx, List.take_append, List.take_of_length_le (by omega)]
  have hcapF : capF cap R = decide (σ.length ≤ cap) := by
    unfold capF
    by_cases hσc : σ.length ≤ cap
    · have hR' : R = MultiTapeTM.frame σ ++ [] := by
        rw [hR, List.take_of_length_le (by simp [Prog.length_frame]; omega)]
      rw [hR', decide_eq_decide]
      simp only [hσc, iff_true]
      exact List.drop_eq_nil_of_le (by simp [Prog.length_frame]; omega)
    · rw [decide_eq_decide]
      simp only [hσc, iff_false]
      intro hnil
      have hl := congrArg List.length hnil
      rw [List.length_drop, hR, List.length_take] at hl
      simp [Prog.length_frame] at hl
      omega
  have hRσ : capF cap R = true → R = MultiTapeTM.frame σ' ++ [] := by
    intro hc
    rw [hcapF, decide_eq_true_eq] at hc
    rw [hσ', if_pos hc, hR, List.take_of_length_le (by simp [Prog.length_frame]; omega)]
  have hif : (if capF cap R then σ' else []) = σ' := by
    rw [hcapF]; by_cases h : σ.length ≤ cap
    · simp [h, hσ']
    · simp [h, hσ']
  rw [verM, Machine.run_andThenLin, machAV, SchnorrM.run_machB (shapeAV _ _ _ _),
    BitString.uniformList_zero, PMF.pure_map, htake, hpre,
    out_AV (pwH pH) (pwP secBits pH) Λ pk m R σ' [] N n cap (by omega)
      (by rw [len_tuple2]; omega) (by omega) (by omega) (by omega) (by rw [len_tuple3]; omega)
      hRσ hσ'l, hif, hcapF, PMF.pure_bind]
  set F := EtMM.flagW (decide (σ.length ≤ cap)) with hF
  have hFl : F.length ≤ 1 := by rw [hF]; unfold EtMM.flagW; split_ifs <;> simp
  set Hin := encodeTuple [pwH pH, Λ, m] with hHin
  have hHl : Hin.length ≤ N := by rw [hHin, len_tuple3]; omega
  rw [List.append_assoc, List.append_assoc, Machine.run_andThenLin,
    Carry.run_onFirst _ n Hin _ (by
      simp only [List.length_append, Prog.length_frame]; omega), PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro wh hwh
  have hwl := length_le_time_of_mem _ _ _ hwh
  have hdl := length_dec1_le wh
  simp only [Function.comp_apply]
  set Vin := encodeTuple [pwS pS, pk, StreamCipher.dec1 wh, σ'] with hVin
  have hVl : Vin.length ≤ 3 * N := by
    rw [hVin, Prog.encodeTuple_cons, Prog.encodeTuple_cons, Prog.encodeTuple_cons,
      Prog.encodeTuple_single]
    simp only [List.length_append, Prog.length_frame]; omega
  have hK := out_KV (pwS pS) wh pk σ' F [] N n (by omega) (by omega) hσ'l (by omega)
    (by rw [← hVin]; omega)
  simp only [List.append_assoc] at hK
  rw [Machine.run_andThenLin, machKV, run_machB_zero (shapeKV _ _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega), hK, PMF.pure_bind,
    Machine.run_andThenLin, Carry.run_onFirst _ n Vin _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    PMF.bind_map, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro wv hwv
  have hvl := length_le_time_of_mem _ _ _ hwv
  simp only [Function.comp_apply]
  rw [machZV, run_machB_zero (shapeZV _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_ZV wv [] _ N (by omega) (by omega)]
  simp

/-- **The output law of `G'`** (on every input). -/
theorem run_genM (x : List Bool) :
    (genM secBits pS pH s hI).run x =
      ((hI.machine CRHash.Alg.setup).run (MultiTapeTM.frame (pwH pH))).bind fun wp =>
        ((s.machine Signature.Alg.keyGen).run (MultiTapeTM.frame (pwS pS))).map fun wg =>
          encodeTuple [encodeTuple [StreamCipher.dec1 wp, (pairOf wg).1],
            encodeTuple [StreamCipher.dec1 wp, (pairOf wg).2]] := by
  set N := Nb secBits pS pH s hI with hN
  set n := nn secBits pS pH s hI with hn
  have hn8 : n = 8 * N := rfl
  have hNdef := Nb_def (secBits := secBits) (pS := pS) (pH := pH) (s := s) (hI := hI)
  rw [← hN] at hNdef
  rw [genM, Machine.run_andThenLin, machAG, SchnorrM.run_machB (shapeAG _),
    BitString.uniformList_zero, PMF.pure_map, out_AG, PMF.pure_bind,
    Machine.run_andThenLin, Carry.run_onFirst _ n _ _ (by
      simp only [List.length_append, Prog.length_frame]; omega), PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro wp hwp
  have hpl := length_le_time_of_mem _ _ _ hwp
  have hdl := length_dec1_le wp
  simp only [Function.comp_apply]
  rw [Machine.run_andThenLin, machKG, run_machB_zero (shapeKG _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_KG wp _ [] N n (by omega) (by simp only [Prog.length_frame]; omega), PMF.pure_bind,
    Machine.run_andThenLin, Carry.run_onFirst _ n _ _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    PMF.bind_map, ← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro wg hwg
  have hgl := length_le_time_of_mem _ _ _ hwg
  simp only [Function.comp_apply]
  rw [machZG, run_machB_zero (shapeZG _ _) n _ (by
      simp only [List.length_append, Prog.length_frame]; omega),
    out_ZG wg _ [] N n (by omega) (by omega) (by rw [len_tuple2]; omega)]

/-! ### The laws of `HashSign.IsHashSignImpl` -/

theorem law_keyGen :
    Signature.keyGen (HashSign.params secBits pH) (impl secBits pS pH s hI) =
      HashSign.keyGenLaw pS pH s hI := by
  rw [Signature.keyGen, out2, Impl.run, machine_keyGen, run_genM, PMF.map_comp,
    HashSign.keyGenLaw, CRHash.setup, Glue.out1_eq_map _ _ (by decide), PMF.bind_map,
    PMF.map_bind]
  simp only [Prog.encodeTuple_single]
  congr 1
  funext wp
  rw [Function.comp_apply, Signature.keyGen, out2, Impl.run, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  simp only [Prog.encodeTuple_single]
  congr 1
  funext wg
  have h2 : (Signature.sig Signature.Alg.keyGen).outputs.length = 2 := by decide
  simp only [Function.comp_apply, h2, pwS]
  rw [show (2 : ℕ) = [encodeTuple [StreamCipher.dec1 wp, (pairOf wg).1],
    encodeTuple [StreamCipher.dec1 wp, (pairOf wg).2]].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem law_signI (Λ sk m : List Bool) (hΛ : Λ.length ≤ (hI.machine CRHash.Alg.setup).time)
    (hsk : sk.length ≤ (s.machine Signature.Alg.keyGen).time) (hm : CRHash.IsMsg pH m) :
    Signature.sign (HashSign.params secBits pH) (impl secBits pS pH s hI) (encodeTuple [Λ, sk]) m =
      HashSign.signLaw pS pH s hI Λ sk m := by
  rw [Signature.sign, Glue.out1_eq_map _ _ (by decide), machine_sign]
  exact law_sign Λ sk m hΛ hsk hm

theorem law_verifyI (Λ pk m σ : List Bool) (hΛ : Λ.length ≤ (hI.machine CRHash.Alg.setup).time)
    (hpk : pk.length ≤ (s.machine Signature.Alg.keyGen).time) (hm : CRHash.IsMsg pH m) :
    Signature.verify (HashSign.params secBits pH) (impl secBits pS pH s hI) (encodeTuple [Λ, pk])
      m σ = HashSign.verLaw pS pH s hI Λ pk m σ := by
  rw [Signature.verify, Glue.out1_eq_map _ _ (by decide), machine_verify,
    show Signature.paramsWord (HashSign.params secBits pH) = pwP secBits pH from rfl,
    run_verM Λ pk m σ hΛ hpk hm, PMF.map_bind, HashSign.verLaw]
  by_cases hσ : σ.length ≤ HashSign.sigCap s
  · simp only [hσ, if_true]
    rw [CRHash.hash, Glue.out1_eq_map _ _ (by decide), PMF.bind_map]
    congr 1
    funext wh
    rw [Function.comp_apply, Signature.verify, Glue.out1_eq_map _ _ (by decide), PMF.map_comp]
    congr 1
    funext wv
    simp [dec1_frame, pwS]
  · simp only [hσ, if_false, PMF.map_comp, Function.comp_def, dec1_frame, EtMM.map_fun_const,
      PMF.bind_const]
    rw [PMF.pure_map, dec1_frame]

/-- **The machines have the laws of hash-and-sign.** -/
theorem isHashSignImpl : HashSign.IsHashSignImpl secBits pS pH s hI (impl secBits pS pH s hI) :=
  ⟨law_keyGen,
    fun Λ hΛ k hk m hm => law_signI Λ k.2 m (len_setup_le pH hI hΛ) (len_keys_le pS s hk).2 hm,
    fun Λ hΛ k hk m σ hm => law_verifyI Λ k.1 m σ (len_setup_le pH hI hΛ)
      (len_keys_le pS s hk).1 hm⟩

end Laws

end Foundations.HashSignM
