import Definitions.Def_Foundations_OkamotoSessionFork
import Definitions.Def_Foundations_SigmaOrRawFields

/-! A session opening takes a dynamic public base and private response prefix.
The published field is the group commitment. Its accompanying private handle
stores the prefix and both sampled nonce coordinates for the later reply. -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace Foundations.OkamotoSessionNonce
open SigabaNeo Cslib DLog IDHostCircuit ShamirRoot
open SigmaOrRawFields (domain)
abbrev Word := List Bool
noncomputable def bundle : Wire domain :=
  let root := root domain
  let draw := root.atField 0
  (draw.atField 0).pair ((root.atField 1).cat ((draw.atField 1).frame))
theorem bundle_run (N : ℕ) (T st pre : Word) (fit : (encodeTuple [encodeTuple [T,st],pre]).length≤N) :
    (bundle.gate N).M.run (encodeTuple [encodeTuple [T,st],pre])=
      PMF.pure (encodeTuple [T,pre++Turing.MultiTapeTM.frame st]) := by
  let x : domain.D N := ⟨_,fit⟩
  apply (bundle.run N x).trans
  apply congrArg PMF.pure
  change encodeTuple [_,_++_] = _
  simp only [bundle,value_at,frame_value]
  simp [root,x,domain,nth_tuple,List.getD]
noncomputable def prepare (P : ZpParams) (t N : ℕ) := first N (SigmaParallel.stage (OkamotoClosedKey.keygen P t))
noncomputable def machine (P : ZpParams) (t N : ℕ) := seq (prepare P t N) (bundle.gate (prepare P t N).bound)
private theorem mapped {α : Type} (S Z : Stage) (μ : PMF α) (w : Word) (input output : α → Word)
    (h : S.M.run w=μ.map input) (step : ∀ r,(input r).length≤S.bound → Z.M.run (input r)=PMF.pure (output r)) :
    (seq S Z).M.run w=μ.map output := by
  refine (Machine.run_andThenLin S.M Z.M w).trans ?_
  refine (congrArg (fun D : PMF Word => D.bind Z.M.run) h).trans ?_
  rw [PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  exact step r (IDHostPacket.size_of_support S w (input r)
    (by rw [h];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩))
theorem run (P : ZpParams) [Fact P.q.Prime] (v : P.Valid) (h : ZMod P.q) (t N : ℕ) (pre : Word)
    (fit : (encodeTuple [P.elt h.val,pre]).length≤N) :
    (machine P t N).M.run (encodeTuple [P.elt h.val,pre])=(Okamoto.drawPair P.q t).map fun r =>
      let model := Okamoto.model P v h
      encodeTuple [model.vword (model.linear 0 r),pre++Turing.MultiTapeTM.frame (model.xword r)] := by
  let draw := OkamotoClosedKey.keygen P t
  let μ := Okamoto.drawPair P.q t
  let m := Okamoto.model P v h
  let msg := fun r => encodeTuple [encodeTuple [m.vword (m.linear 0 r),m.xword r],pre]
  let w := encodeTuple [P.elt h.val,pre]
  have start : (prepare P t N).M.run w=μ.map msg := by
    have a := Carry.run_onFirst draw N (P.elt h.val) (encodeTuple [pre]) fit
    rw [show draw.run (P.elt h.val)=_ from OkamotoClosedKey.law P t v h,PMF.map_comp] at a
    exact a
  let S := prepare P t N
  exact mapped S (bundle.gate S.bound) μ w msg
    (fun r => encodeTuple [m.vword (m.linear 0 r),pre++Turing.MultiTapeTM.frame (m.xword r)]) start
    (fun r fit => bundle_run S.bound (m.vword (m.linear 0 r)) (m.xword r) pre fit)
end Foundations.OkamotoSessionNonce
