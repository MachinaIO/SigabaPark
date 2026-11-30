import Definitions.Def_Foundations_HomSigmaTape
/-! # Distribution laws for sampling, committing, responding and public simulation -/
set_option maxRecDepth 8192
namespace Foundations.HomSigmaTape
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot RSAHashStages RSAHashWires
variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H}
variable {K : Kit} {μ : PMF G} (L : Laws D f K μ)
include L
theorem first (pw : W) (x : G) (y : H) :
    (commit K pw.length).M.run (encodeTuple [pw,D.src x,D.dst y])=
      μ.map (fun r => encodeTuple [D.dst (f r),D.src r]) := by
  rw [commit,bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen])]
  change (K.sample.run []).bind _=_
  rw [L.sample,PMF.bind_map,←PMF.bind_pure_comp]
  congr 1;funext r
  simp only [Function.comp_apply]
  rw [bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen])]
  change (K.hom.run (D.src r)).bind _=_
  rw [L.hom,PMF.pure_bind]
  simpa [outputPair,eval] using route_run _ (outputPair 0 1) [D.dst (f r),D.src r,pw,D.src x,D.dst y] (by simp [sizes,L.srcLen,L.dstLen])
theorem second (pw : W) (x : G) (y : H) (r : G) (c : W) (hc : c.length=K.challenge) :
    (respond K pw.length).M.run (encodeTuple [pw,D.src x,D.dst y,D.src r,c])=
      PMF.pure (encodeTuple [D.src (r*x^(value c))]) := by
  rw [respond,bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,hc])]
  change (K.actG.run (encodeTuple [D.src r,D.src x,[false],c])).bind _=_
  rw [L.actG _ _ false c (.inl hc),PMF.pure_bind]
  simpa [output1,eval] using route_run _ output1 [D.src (r*x^(value c)),pw,D.src x,D.dst y,D.src r,c]
    (by simp [sizes,L.srcLen,L.dstLen,hc])
theorem sim (pw : W) (y : H) (c : W) (hc : c.length=K.challenge) :
    (simulate K pw.length).M.run (encodeTuple [pw,D.dst y,c])=
      μ.map fun z => encodeTuple [D.dst (f z/y^(value c)),D.src z] := by
  rw [simulate,bind_law _ _ _ _ _ (by simp [sizes,L.dstLen,hc])]
  change (K.sample.run []).bind _=_
  rw [L.sample,PMF.bind_map,←PMF.bind_pure_comp]
  congr 1;funext z
  simp only [Function.comp_apply]
  rw [bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,hc])]
  change (K.hom.run (D.src z)).bind _=_
  rw [L.hom,PMF.pure_bind,bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,hc])]
  change (K.actH.run (encodeTuple [D.dst (f z),D.dst y,[true],c])).bind _=_
  rw [L.actH _ _ true c hc,PMF.pure_bind]
  simpa [outputPair,eval,div_eq_mul_inv] using route_run _ (outputPair 0 2)
    [D.dst (f z/y^(value c)),D.dst (f z),D.src z,pw,D.dst y,c] (by simp [sizes,L.srcLen,L.dstLen,hc])
end Foundations.HomSigmaTape
