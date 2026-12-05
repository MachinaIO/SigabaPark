import Definitions.Def_Foundations_CramerShoup_ReductionDraw

/-! # Tape initialization for the KDF and symmetric reductions

The KDF initializer retains its challenge and appends the independent line and
second-coordinate exponents. The cipher initializer retains all three exponents,
including the line exponent needed by off-prefix decryption.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
variable (C : CramerShoup.Comp)

def appendExp (x : List Bool) (a : ℕ) := x ++ MultiTapeTM.frame (ex C a)

theorem length_appendExp (x : List Bool) (a : ℕ) :
    (appendExp C x a).length = x.length + expFrameLen C := by
  simp [appendExp,ex,expFrameLen,length_toBits]

noncomputable def redPair (t : ℕ) := (drawM C t).andThenLin (drawM C t)

theorem run_redPair (hv : C.P.Valid) (t : ℕ) (x : List Bool)
    (hx : x.length + expFrameLen C ≤ nn C) :
    (redPair C t).run x = (NumberKit.expSampler C.P.q t).bind fun a =>
      (NumberKit.expSampler C.P.q t).map fun g => appendExp C (appendExp C x a) g := by
  rw [redPair,Machine.run_andThenLin,run_drawM C hv t x (by omega),PMF.bind_map]
  apply congrArg
  funext a
  exact run_drawM C hv t _ (by change (appendExp C x a).length ≤ _; rwa [length_appendExp])

noncomputable def cipherSeed (t : ℕ) :=
  (restDraw C t).andThenLin ((drawM C t).andThenLin (redPair C t))

noncomputable def kdfSeed (t : ℕ) := (reductionDraw C t).andThenLin (redPair C t)

theorem bounded_redPair : Bounded redPair := Bounded.seq bounded_draw bounded_draw
theorem bounded_cipherSeed : Bounded cipherSeed :=
  Bounded.seq bounded_restDraw (Bounded.seq bounded_draw bounded_redPair)
theorem bounded_kdfSeed : Bounded kdfSeed := Bounded.seq bounded_reductionDraw bounded_redPair

private theorem seed_space (r : CramerShoup.Rest) (hs : r.s.length = C.pH.keyLen) :
    (st C r).length + 2 * expFrameLen C ≤ nn C ∧
    (MultiTapeTM.frame (st C r)).length + Nb C + expFrameLen C ≤ nn C := by
  have hk : C.pH.keyLen ≤ Sz C := by unfold Sz; omega
  have hw := width_le_Sz C
  simp only [st,ex,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,
    List.length_nil,length_toBits,hs,expFrameLen,W,DHM.DHImpl.W,nn,Nb]
  omega

theorem run_cipherSeed (hv : C.P.Valid) (t : ℕ) (x : List Bool) :
    let D := NumberKit.expSampler C.P.q t
    (cipherSeed C t).run x = (CramerShoup.restLaw C D).bind fun r =>
      D.bind fun a => D.bind fun b => D.map fun g =>
        appendExp C (appendExp C (appendExp C (st C r) a) b) g := by
  dsimp only
  rw [cipherSeed,Machine.run_andThenLin,run_restDraw C hv,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  simp only [Function.comp_apply]
  have h := (seed_space C r (rest_bounds C hv t hr).1).1
  rw [Machine.run_andThenLin,run_drawM C hv _ _ (by omega),PMF.bind_map]
  apply congrArg
  funext a
  apply run_redPair C hv
  change (appendExp C _ _).length + _ ≤ _
  rw [length_appendExp]
  omega

theorem run_kdfSeed (hv : C.P.Valid) (t : ℕ) (x : List Bool) (hx : x.length ≤ Nb C) :
    let D := NumberKit.expSampler C.P.q t
    (kdfSeed C t).run x = (CramerShoup.restLaw C D).bind fun r =>
      D.bind fun a => D.map fun g =>
        appendExp C (appendExp C (MultiTapeTM.frame (st C r) ++ x) a) g := by
  dsimp only
  have hw := width_le_Sz C
  rw [kdfSeed,Machine.run_andThenLin,run_reductionDraw C hv _ _ (by unfold nn Nb at *; omega),
    PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro r hr
  apply run_redPair C hv
  have h := (seed_space C r (rest_bounds C hv t hr).1).2
  rw [List.length_append]
  omega

theorem kdf_input_fits (β : ℕ) (z : List Bool) (hz : z.length = C.pK.zLen) :
    (encodeTuple [KDF.paramsWord C.pK,C.P.elt β,z]).length ≤ Nb C := by
  have hp : (pwK C).length ≤ Sz C := by unfold Sz; omega
  have hz' : C.pK.zLen ≤ (pwK C).length := by
    simp [pwK,KDF.paramsWord,encodeTuple_cons,encodeTuple_nil,unary]; omega
  have hw := width_le_Sz C
  change (encodeTuple [pwK C,C.P.elt β,z]).length ≤ _
  simp [encodeTuple_cons,encodeTuple_nil,length_elt,hz,Nb]
  omega

end Foundations.CSM
