import Definitions.Def_Foundations_LinearSigma_PipelineCommit
import Definitions.Def_Foundations_LinearSigma_PipelineRespond
import Definitions.Def_Foundations_LinearSigma_PipelineVerify
import Definitions.Def_Foundations_LinearSigma_PipelineExtract
import Definitions.Def_Foundations_LinearSigma_PipelineSimulate

/-! # All five algorithms of the generic linear Sigma protocol -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM
open TDFExchange (router cap routeK)
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {q n t : ℕ} [Fact q.Prime] {V Y : Type} [AddCommGroup V] [Module (ZMod q) V] [Nonempty Y]
variable {M : Model q (Vec q n) V Y} {p : SigmaProtocol.Params} (K : Arithmetic M t p)
local notation "pw" => SigmaProtocol.paramsWord M.rel p

noncomputable def verifier := (router (guardRoute (base K))).andThenLin (verifyStage0 K)
noncomputable def implementation : Impl SigmaProtocol.sig where
  machine := ![commitStage0 K, respondStage0 K, verifier K, extractStage0 K, simulateStage0 K]
  deterministic a h := by
    fin_cases a
    · contradiction
    · contradiction
    · exact Carry.deterministic_andThenLin _ _ (det_router _) (verifyStage0_det K)
    · exact extractStage0_det K
    · contradiction

theorem xfit (x) : (M.xword x).length ≤ room K := (K.xwidth x).trans (width_room K)
theorem yfit (y) : (M.yword y).length ≤ room K := (K.ywidth y).trans (width_room K)
theorem vfit (v) : (M.vword v).length ≤ room K := (K.vwidth v).trans (width_room K)
theorem pwfit : (pw).length ≤ room K := by unfold room base; omega
theorem cfit {c} (hc : SigmaProtocol.IsChal p c) : c.length ≤ room K := by rw [hc]; unfold room base; omega

private theorem outTwo {A : Type} {Alg : Type} {sig : Alg → AlgSig} (im : Impl sig) (a : Alg) (paramWord : List Bool)
    (xs : List (List Bool)) (μ : PMF A) (y₁ y₂ : A → List Bool)
    (hlen : (sig a).outputs.length = 2)
    (h : (im.machine a).run (encodeTuple (paramWord :: xs)) = μ.map fun u => encodeTuple [y₁ u, y₂ u]) :
    out2 im a paramWord xs = μ.map fun u => (y₁ u, y₂ u) := by
  simp only [out2, Impl.run, h, PMF.map_comp, hlen]
  congr 1
  funext u
  simp only [Function.comp_apply]
  rw [show (2 : ℕ) = [y₁ u, y₂ u].length from rfl, decodeTuple_encodeTuple]
  rfl

theorem commit_law (x y) : SigmaProtocol.commit (R := M.rel) p (implementation K) x y =
    (draws q t n).map (fun r => (M.vword (M.linear y r),M.xword r)) := by
  unfold SigmaProtocol.commit
  apply outTwo _ _ _ _ (draws q t n) _ _ rfl
  change (commitStage0 K).run _ = _
  rw [commitStage0_run K _ _ _ (pwfit K) (xfit K _) (yfit K _),← unpack_uniform,PMF.map_comp]
  apply congrArg (fun f => (BitString.uniformList (t*n)).map f)
  funext coins
  simp [commitStage1Result,commitStage2Result,commitStage3Result,operation,Function.comp_def]

theorem simulate_law (y) (c) (hc : SigmaProtocol.IsChal p c) :
    SigmaProtocol.simulate (R := M.rel) p (implementation K) y c =
      (draws q t n).map (fun a => (M.vword (M.linear y a - challenge q c • M.target y),M.xword a)) := by
  unfold SigmaProtocol.simulate
  apply outTwo _ _ _ _ (draws q t n) _ _ rfl
  change (simulateStage0 K).run _ = _
  rw [simulateStage0_run K _ _ _ (pwfit K) (yfit K _) (cfit K hc),← unpack_uniform,PMF.map_comp]
  apply congrArg (fun f => (BitString.uniformList (t*n)).map f)
  funext coins
  simp [simulateStage1Result,simulateStage2Result,simulateStage3Result,simulateStage4Result,
    simulateStage5Result,simulateStage6Result,operation,Function.comp_def]

theorem respond_law (x y r c) (hc : SigmaProtocol.IsChal p c) :
    SigmaProtocol.respond (R := M.rel) p (implementation K) x y (M.xword r) c =
      PMF.pure (M.xword (r+challenge q c • x)) := by
  unfold SigmaProtocol.respond
  apply DHM.DHImpl.out1_of_run _ _ _ _ _ rfl
  change (respondStage0 K).run _ = _
  rw [respondStage0_run K _ _ _ _ _ (pwfit K) (xfit K _) (yfit K _) (xfit K _) (cfit K hc)]
  simp [respondStage0Result,respondStage1Result,respondStage2Result,operation]

theorem extract_law (y b a a' c d) (hc : SigmaProtocol.IsChal p c) (hd : SigmaProtocol.IsChal p d) :
    SigmaProtocol.extract (R := M.rel) p (implementation K) y (M.vword b) c (M.xword a) d (M.xword a') =
      PMF.pure (M.xword ((challenge q c - challenge q d)⁻¹ • (a-a'))) := by
  unfold SigmaProtocol.extract
  apply DHM.DHImpl.out1_of_run _ _ _ _ _ rfl
  change (extractStage0 K).run _ = _
  rw [extractStage0_run K _ _ _ _ _ _ _ (pwfit K) (yfit K _) (vfit K _) (cfit K hc) (xfit K _) (cfit K hd) (xfit K _)]
  simp [extractStage0Result,extractStage1Result,extractStage2Result,extractStage3Result,
    extractStage4Result,operation,K.scalar.decode]

theorem verify_result (headerWord y u c z : Word) :
    verifyStage0Result K headerWord y u c z = encodeTuple [encBit (decide ((u,z) =
      (M.vword (M.linear (read M.yword y) (read M.xword z) - challenge q c • M.target (read M.yword y)),
       M.xword (read M.xword z))))] := by
  simp [verifyStage0Result,verifyStage1Result,verifyStage2Result,verifyStage3Result,
    verifyStage4Result,verifyStage5Result,verifyStage6Result,operation]

theorem verify_law (y u c z) (hc : SigmaProtocol.IsChal p c) :
    SigmaProtocol.Accepting (R := M.rel) p (implementation K) y u c z ↔
      ∃ (b : V) (a : Vec q n), u = M.vword b ∧ z = M.xword a ∧
        M.linear y a = b + challenge q c • M.target y := by
  let input := encodeTuple [pw,M.yword y,u,c,z]
  have raw : (implementation K).machine SigmaProtocol.Alg.verify = verifier K := rfl
  have test (answer : Bool) (h : (verifier K).run input = PMF.pure (encodeTuple [encBit answer])) :
      SigmaProtocol.Accepting (R := M.rel) p (implementation K) y u c z ↔ answer = true := by
    unfold SigmaProtocol.Accepting SigmaProtocol.verify
    rw [DHM.DHImpl.out1_of_run _ _ _ _ _ rfl (by simpa only [raw] using h)]
    cases answer <;> simp [encBit,PMF.pure_apply]
  have hvalid (a : Vec q n) (b : V) (hu : u = M.vword b) (hz : z = M.xword a) :
      input.length ≤ limit (base K) := by
    have := K.vwidth b
    have := K.xwidth a
    have := K.ywidth y
    have hcl : c.length = p.chalLen := hc
    simp [input,hu,hz,Prog.encodeTuple_cons,Prog.encodeTuple_nil,limit,base,hcl]; omega
  by_cases hs : input.length ≤ limit (base K)
  · have hz : z.length ≤ room K := by
      simp [input,Prog.encodeTuple_cons,Prog.encodeTuple_nil,limit] at hs; unfold room; omega
    have hu : u.length ≤ room K := by
      simp [input,Prog.encodeTuple_cons,Prog.encodeTuple_nil,limit] at hs; unfold room; omega
    let a := read M.xword z
    let b := M.linear y a - challenge q c • M.target y
    have run : (verifier K).run input = PMF.pure (encodeTuple [encBit (decide ((u,z)=(M.vword b,M.xword a)))]) := by
      rw [verifier,Machine.run_andThenLin,guard_run,if_pos hs,PMF.pure_bind]
      dsimp only [input]
      rw [verifyStage0_run K _ _ _ _ _ (pwfit K) (yfit K _) hu (cfit K hc) hz,verify_result,read_word]
    rw [test _ run,decide_eq_true_eq]
    constructor
    · intro h
      exact ⟨b,a,congrArg Prod.fst h,congrArg Prod.snd h,(sub_add_cancel _ _).symm⟩
    · rintro ⟨b',a',rfl,rfl,he⟩
      simp [a,b,he]
  · have hn (v : V) : bad (base K) ≠ M.vword v := by
      have := K.vwidth v
      intro eq
      have ll := congrArg List.length eq
      simp [bad,base] at ll; omega
    have h0 : ([] : Word).length ≤ room K := Nat.zero_le _
    have hb : (bad (base K)).length ≤ room K := by simp [bad,room] <;> omega
    have run : (verifier K).run input = PMF.pure (encodeTuple [encBit false]) := by
      rw [verifier,Machine.run_andThenLin,guard_run,if_neg hs,PMF.pure_bind,dummy,
        verifyStage0_run K _ _ _ _ _ h0 h0 hb h0 h0,verify_result]
      simp [Prod.ext_iff,hn]
    rw [test _ run]
    constructor
    · exact fun h => Bool.noConfusion h
    · rintro ⟨b,a,hu,hz,_⟩; exact False.elim (hs (hvalid a b hu hz))

theorem laws : Laws M p (draws q t n) (implementation K) :=
  ⟨commit_law K,respond_law K,verify_law K,fun y b a a' c c' hc hd _ => extract_law K y b a a' c c' hc hd,
    simulate_law K⟩

end Foundations.LinearSigma.Generic
