import Definitions.Def_Foundations_ThresholdFixedHosts

/-! # Submission to the actual ordinary signature verifier -/
namespace Foundations.GenericThresholdSig.Adaptive
open SigabaNeo Cslib Threshold SecurityTrace
open ThresholdOracleProjection (observe)
open ThresholdAuxiliaryKeys (Pair)

noncomputable def submission (p : ThresholdSig.Params) (B j : ℕ) (out : Word) :=
  match candidate p B j out with
  | some (m,v) => encodeTuple [m,v]
  | none => []

noncomputable def execute {τ : Type} (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (j : Fin p.n) (A : Machine 2) (x : Pair) (vk : Word) (host : Fin 1 × Word → StateT τ PMF Word)
    (initial : τ) := A.runWith (handler p b S j (publicView x.1 x.2 vk) (auxiliarySecrets x.1 x.2) host)
      (ThresholdSig.paramsWord p) (.fresh,initial)

noncomputable def verifyResult (b : Signature.Params) (S : Impl Signature.sig) (vk : Word) (out : Word)
    (log : Log) : PMF Signature.Outcome :=
  match decodeArgs 2 out with
  | some [m,v] => (Signature.verify b S vk m v).map (fun y => (some (m,v),log,y))
  | _ => PMF.pure (none,log,[])

theorem submit_wins (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B : ℕ) (j : Fin p.n) (x : Pair) (vk : Word) (hp : x.1.length=j.val)
    (hs : x.2.length=p.n-j.val-1) (lens : b.msgLens=p.msgLens) (r : Word × Mode × Log)
    (win : extracted p b S B (j.val+1) (publicView x.1 x.2 vk) (observe (fun s => alive (view s)) r)) :
    ∀ y ∈ (verifyResult b S vk (submission p B (j.val+1) r.1) r.2.2).support, Signature.Wins b y := by
  rcases r with ⟨out,⟨mode,log⟩⟩
  cases mode <;> simp [extracted,view,alive,observe] at win
  obtain ⟨m,v,hcand,hfresh,hm,valid⟩ := win
  have len : (x.1.map Prod.fst ++ vk :: x.2.map Prod.fst).length=p.n := by simp [hp,hs];omega
  have key : share p.n (publicView x.1 x.2 vk) (j.val+1)=vk := by
    unfold share publicView
    rw [show decodeTuple p.n (encodeTuple _) = _ from len ▸ decodeTuple_encodeTuple _]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right,hp]
  rw [key] at valid
  have parsed : decodeArgs 2 (encodeTuple [m,v])=some [m,v] := CPACipher.decodeArgs_encodeTuple [m,v]
  intro y hy
  simp only [submission,hcand,verifyResult,parsed,PMF.mem_support_map_iff] at hy
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨by simpa [Signature.IsMsg,ThresholdSig.IsMsg,lens] using hm,valid w hw,by simpa using hfresh⟩

/-- A machine realizing the extracted output and real signing history participates directly in Attack Game 13.1. -/
theorem base_bound (p : ThresholdSig.Params) (b : Signature.Params) (S : Impl Signature.sig)
    (B : ℕ) (j : Fin p.n) (A : Machine 2) (x : Pair) (hp : x.1.length=j.val)
    (hs : x.2.length=p.n-j.val-1) (lens : b.msgLens=p.msgLens) (R : Machine 1)
    (run : ∀ z ∈ (Signature.keyGen b S).support,
      R.runWith (Signature.signOracle b S none z.2) (encodeTuple [Signature.paramsWord b,z.1]) [] =
      (execute p b S j A x z.1 (Signature.signOracle b S none z.2) []).map
        (fun r => (submission p B (j.val+1) r.1,r.2.2))) :
    prob ((Signature.keyGen b S).bind (embeddedWin p b S B j A x.1 x.2)) (·=true) ≤
      prob (Signature.forgeExp b S none R) (Signature.Wins b) := by
  classical
  let draw := fun z : Key => execute p b S j A x z.1 (Signature.signOracle b S none z.2) []
  let joint := (Signature.keyGen b S).bind (fun z => (draw z).map (fun r => (z,r)))
  let W := fun u : Key × Word × Mode × Log => extracted p b S B (j.val+1) (publicView x.1 x.2 u.1.1) (observe (fun s => alive (view s)) u.2)
  let verify := fun u : Key × Word × Mode × Log => verifyResult b S u.1.1 (submission p B (j.val+1) u.2.1) u.2.2.2
  have left : (Signature.keyGen b S).bind (embeddedWin p b S B j A x.1 x.2) = joint.map (fun u => decide (W u)) := by
    simp only [joint,PMF.map_bind,PMF.map_comp,Function.comp_def];rfl
  have right : Signature.forgeExp b S none R = joint.bind verify := by
    unfold Signature.forgeExp joint
    rw [PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    rw [run z hz,PMF.bind_map,PMF.bind_map];rfl
  rw [left,right]
  have h := HashSign.prob_le_bind joint verify _ W (fun u _ hu => submit_wins p b S B j x u.1.1 hp hs lens u.2 hu)
  simpa only [prob,PMF.toOuterMeasure_map_apply,Set.preimage,Set.mem_setOf_eq,decide_eq_true_eq] using h

end Foundations.GenericThresholdSig.Adaptive
