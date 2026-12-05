import Definitions.Def_Foundations_HomScalarExtraction
import Definitions.Def_Foundations_HomSigmaVerifier
/-! # Group and verifier operations for the scalar-free input interface
The compiler receives only group encodings, sampling, homomorphism evaluation,
group action, division and membership. Its public integer arithmetic is internal. -/
set_option maxRecDepth 8192
namespace Foundations.HomScalarOps
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot RSAHashStages RSAHashWires HomSigmaTape
structure Operations {G H : Type} [CommGroup G] [CommGroup H] (D : Encoding G H) (f : G →* H)
    (K : Kit) (μ : PMF G) : Prop where
  srcLen : ∀ a,(D.src a).length=K.group
  dstLen : ∀ a,(D.dst a).length=K.target
  one : K.identity=D.src 1
  sample : K.sample.run []=μ.map D.src
  hom : ∀ x,K.hom.run (D.src x)=PMF.pure (D.dst (f x))
  actG : ∀ a b (neg : Bool) (bits : W), (bits.length=K.challenge ∨ bits.length=K.magnitude) → K.actG.run (encodeTuple [D.src a,D.src b,[neg],bits])=
    PMF.pure (D.src (a*(if neg then (b^(value bits))⁻¹ else b^(value bits))))
  actH : ∀ a b (neg : Bool) (bits : W), bits.length=K.challenge → K.actH.run (encodeTuple [D.dst a,D.dst b,[neg],bits])=
    PMF.pure (D.dst (a*(if neg then (b^(value bits))⁻¹ else b^(value bits))))
  divide : ∀ a b,K.divide.run (encodeTuple [D.src a,D.src b])=PMF.pure (D.src (a/b))
  member : ∀ a : W,a.length=K.group → ∀ b : Bool,(b=true ↔ ∃ x,D.src x=a) →
    K.member.run a=PMF.pure [b]

variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H}
variable {K : Kit} {μ : PMF G} (L : Operations D f K μ)
include L
theorem first_run (pw : W) (x : G) (y : H) :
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
theorem second_run (pw : W) (x : G) (y : H) (r : G) (c : W) (hc : c.length=K.challenge) :
    (respond K pw.length).M.run (encodeTuple [pw,D.src x,D.dst y,D.src r,c])=
      PMF.pure (encodeTuple [D.src (r*x^(value c))]) := by
  rw [respond,bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,hc])]
  change (K.actG.run (encodeTuple [D.src r,D.src x,[false],c])).bind _=_
  rw [L.actG _ _ false c (.inl hc),PMF.pure_bind]
  simpa [output1,eval] using route_run _ output1 [D.src (r*x^(value c)),pw,D.src x,D.dst y,D.src r,c]
    (by simp [sizes,L.srcLen,L.dstLen,hc])
theorem sim_run (pw : W) (y : H) (c : W) (hc : c.length=K.challenge) :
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
open Classical in
theorem decide_run (pw : W) (y : H) (t c : W) (z : G) (ht : t.length=K.target) (hc : c.length=K.challenge) :
    (decision K pw.length).M.run (encodeTuple [pw,D.dst y,t,c,D.src z])=
      PMF.pure (encodeTuple [[decide (D.dst (f z/y^(value c))=t)]]) := by
  rw [decision,bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,ht,hc])]
  change (K.hom.run (D.src z)).bind _=_
  rw [L.hom,PMF.pure_bind,bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,ht,hc])]
  change (K.actH.run (encodeTuple [D.dst (f z),D.dst y,[true],c])).bind _=_
  rw [L.actH _ _ true c hc,PMF.pure_bind,call_law _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,ht,hc])]
  simpa [outputPair,eval,div_eq_mul_inv] using GQTape.compare_run K.target (D.dst (f z/y^(value c))) t (by simp [L.dstLen]) ht.le
include L
open Classical in
theorem check_run (pw : W) (y : H) (t c z : W) (hc : c.length=K.challenge) :
    (verify K pw.length).run (encodeTuple [pw,D.dst y,t,c,z])=
      PMF.pure (if shape K t z then encodeTuple [[decide (Valid D f y t c z)]] else []) := by
  let ks := sizes K pw.length 2
  have len : 0<(GQIDVerifier.layout ks).length := by
    simp [ks,sizes,GQIDVerifier.layout,SigmaPacket.layout,LamportCanonU.frame_length]
  rw [verify,SigmaClosedGuard.run _ _ len]
  have iff : LamportCanonU.FitsWord (GQIDVerifier.layout ks) (encodeTuple [pw,D.dst y,t,c,z]) ↔ shape K t z := by
    rw [GQIDVerifier.layout_match]
    simp [ks,sizes,shape,L.dstLen,hc]
  by_cases sh : shape K t z
  · obtain ⟨ht,hz⟩ := sh
    rw [dite_eq_left (iff.mpr ⟨ht,hz⟩),if_pos (show shape K t z from ⟨ht,hz⟩)]
    by_cases ex : ∃ a,D.src a=z
    · obtain ⟨a,rfl⟩ := ex
      have mem := L.member (D.src a) hz true (by simp)
      have go := SigmaGate.run_gated ks (.reg 4) (SigmaParallel.stage K.member) (decision K pw.length)
        (encodeTuple [[false]]) [pw,D.dst y,t,c,D.src a] (by simp [ks,sizes,L.dstLen,L.srcLen,ht,hc]) true mem
      rw [go,if_pos rfl,decide_run L pw y t c a ht hc]
      have e : Valid D f y t c (D.src a) ↔ D.dst (f a/y^(value c))=t := by
        constructor
        · rintro ⟨b,u,v⟩;exact D.src.injective u ▸ v
        · intro v;exact ⟨a,rfl,v⟩
      simp [e]
    · have mem := L.member z hz false (by simp [ex])
      have go := SigmaGate.run_gated ks (.reg 4) (SigmaParallel.stage K.member) (decision K pw.length)
        (encodeTuple [[false]]) [pw,D.dst y,t,c,z] (by simp [ks,sizes,L.dstLen,ht,hc,hz]) false mem
      have no : ¬Valid D f y t c z := fun ⟨a,e,_⟩ => ex ⟨a,e⟩
      rw [go];simp [no]
  · simp [iff,sh]
end Foundations.HomScalarOps
