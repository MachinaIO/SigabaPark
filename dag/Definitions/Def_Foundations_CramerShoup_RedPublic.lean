import Definitions.Def_Foundations_CramerShoup_RedPublicFields

/-! # Public-key initialization of the DDH reduction -/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable (C : CramerShoup.Comp)

def ddhTable (u v w : List Bool) (r : CramerShoup.Rest) :=
  let g := C.P.elt 1
  let first := fun a => powerWord C (C.P.elt 0) g (ex C a)
  let second := fun a b => pairPower C g u a b
  [powerWord C (second r.σ₁ r.τ₁) (second r.σ₂ r.τ₂) [],second r.σ₂ r.τ₂,first r.σ₂,
   second r.σ₁ r.τ₁,first r.σ₁,second r.σ r.τ,first r.σ,qPower C u,qPower C g] ++
    ddhArgs C u v w r

theorem ddhArgs_fit (u v w : List Bool) (r : CramerShoup.Rest)
    (hu : u.length = C.P.width) (hv : v.length = C.P.width) (hw : w.length = C.P.width)
    (hs : r.s.length = C.pH.keyLen) : Fits C (ddhArgs C u v w r) := by
  have hparam : 1 ≤ (pwE C).length := by
    simp [pwE,PKE.paramsWord,encodeTuple_cons,encodeTuple_nil]; omega
  have hsize : C.P.width + C.pH.keyLen + 2 ≤ Sz C := by unfold Sz; omega
  intro x hx
  simp only [ddhArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;>
    simp [st,encodeTuple_cons,encodeTuple_nil,ex,W,DHM.DHImpl.W,length_toBits,length_elt,hu,hv,hw,hs] <;> omega

theorem ddhTable_fits (u v w : List Bool) (r : CramerShoup.Rest) (h : Fits C (ddhArgs C u v w r)) :
    Fits C (ddhTable C u v w r) := by
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with h|h|h|h|h|h|h|h|h <;> rw [h] <;>
      simp [powerWord,pairPower,qPower,length_toBits] <;> have := width_le_Sz C <;> omega
  · exact h x hx

theorem run_ddhPublicTail (hv : C.P.Valid) (α β γ : ℕ) (r : CramerShoup.Rest)
    (hs : r.s.length = C.pH.keyLen) (ha : r.σ < C.P.q) (hb : r.τ < C.P.q)
    (ha₁ : r.σ₁ < C.P.q) (hb₁ : r.τ₁ < C.P.q) (ha₂ : r.σ₂ < C.P.q) (hb₂ : r.τ₂ < C.P.q) :
    (((ddhFields C).machine C).andThenLin ((chain_vq C).andThenLin ((ddhPublicPack C).machine C))).run
      (MultiTapeTM.frame (st C r) ++ (C.P.elt α ++ C.P.elt β ++ C.P.elt γ)) =
      PMF.pure (encodeTuple [CramerShoup.pkWord C α r,st C r ++ encodeTuple [C.P.elt β,C.P.elt γ]]) := by
  let u := C.P.elt α
  let v := C.P.elt β
  let w := C.P.elt γ
  have hu : u.length = C.P.width := length_elt _
  have hlv : v.length = C.P.width := length_elt _
  have hw : w.length = C.P.width := length_elt _
  have hf := ddhArgs_fit C u v w r hu hlv hw hs
  have law : (chain_vq C).run (encodeTuple (ddhArgs C u v w r)) =
      PMF.pure (encodeTuple (ddhTable C u v w r)) :=
    run_chain C hv [] (C.P.elt 1) u (ex C r.σ) (ex C r.τ) (ex C r.σ₁) (ex C r.τ₁)
      (ex C r.σ₂) (ex C r.τ₂) r.s (st C r ++ encodeTuple [v,w]) (residue_elt C hv 1) (residue_elt C hv α) hf
  have pk : ddhPubFields (ddhTable C u v w r) =
      [r.s,u,C.P.elt (CramerShoup.hE C α r),C.P.elt (CramerShoup.h1E C α r),C.P.elt (CramerShoup.h2E C α r)] := by
    change [r.s,u,pairPower C (C.P.elt 1) u r.σ r.τ,pairPower C (C.P.elt 1) u r.σ₁ r.τ₁,
      pairPower C (C.P.elt 1) u r.σ₂ r.τ₂] = _
    simp [u,pairPower_elt C hv 1 α _ _ ha hb,pairPower_elt C hv 1 α _ _ ha₁ hb₁,
      pairPower_elt C hv 1 α _ _ ha₂ hb₂,CramerShoup.hE,CramerShoup.h1E,CramerShoup.h2E,elt_mod_q hv]
  have hpk : (encodeTuple (ddhPubFields (ddhTable C u v w r))).length ≤ Nb C := by
    rw [pk]
    have hk : C.pH.keyLen + C.P.width + 1 ≤ Sz C := by unfold Sz; omega
    simp [encodeTuple_cons,encodeTuple_nil,length_elt,hs,hu,Nb]; omega
  change ((((ddhFields C).machine C).andThenLin ((chain_vq C).andThenLin ((ddhPublicPack C).machine C))).run (MultiTapeTM.frame (st C r) ++ (u ++ v ++ w))) = _
  rw [Machine.run_andThenLin,run_ddhFields C u v w r hu hlv hw hs,PMF.pure_bind,
    Machine.run_andThenLin,law,PMF.pure_bind,run_ddhPublicPack C _ (ddhTable_fits C _ _ _ _ hf) rfl hpk,pk]
  rfl

private theorem sampleThen {R : Type} (M N : Machine) (x : List Bool) (μ : PMF R)
    (f g : R → List Bool) (hM : M.run x = μ.map f)
    (hN : ∀ r ∈ μ.support, N.run (f r) = PMF.pure (g r)) :
    (M.andThenLin N).run x = μ.map g := by
  rw [Machine.run_andThenLin,hM,PMF.bind_map,← PMF.bind_pure_comp (f := g)]
  exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ hN

theorem run_ddhPublic (hv : C.P.Valid) (t α β γ : ℕ) :
    (ddhPublic C t).run (C.P.elt α ++ C.P.elt β ++ C.P.elt γ) =
      (CramerShoup.restLaw C (NumberKit.expSampler C.P.q t)).map (fun r =>
        encodeTuple [CramerShoup.pkWord C α r,st C r ++ encodeTuple [C.P.elt β,C.P.elt γ]]) := by
  apply sampleThen (reductionDraw C t)
    (((ddhFields C).machine C).andThenLin ((chain_vq C).andThenLin ((ddhPublicPack C).machine C)))
    _ _ _ _ (run_ddhDraw C hv t α β γ)
  intro r hr
  obtain ⟨hs,ha,hb,ha₁,hb₁,ha₂,hb₂⟩ := rest_bounds C hv t hr
  exact run_ddhPublicTail C hv α β γ r hs ha hb ha₁ hb₁ ha₂ hb₂

end Foundations.CSM
