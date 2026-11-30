import Definitions.Def_Foundations_HomSigmaHonest
/-! # Total verification for the compiled homomorphism protocol
A raw accepting response encodes a genuine source-group element. The target
encoding is injective, so equality of the recomputed commitment suffices. -/
namespace Foundations.HomSigmaTape
open SigabaNeo SigabaNeo.Tape.Prog Cslib RSAHashWires RSAHashStages ShamirRoot
variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H}
variable {K : Kit} {μ : PMF G} (L : Laws D f K μ)
def Valid (D : Encoding G H) (f : G →* H) (y : H) (t c z : W) :=
  ∃ a : G,D.src a=z ∧ D.dst (f a/y^(value c))=t
include L
open Classical in
theorem core (pw : W) (y : H) (t c : W) (z : G) (ht : t.length=K.target) (hc : c.length=K.challenge) :
    (decision K pw.length).M.run (encodeTuple [pw,D.dst y,t,c,D.src z])=
      PMF.pure (encodeTuple [[decide (D.dst (f z/y^(value c))=t)]]) := by
  rw [decision,bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,ht,hc])]
  change (K.hom.run (D.src z)).bind _=_
  rw [L.hom,PMF.pure_bind,bind_law _ _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,ht,hc])]
  change (K.actH.run (encodeTuple [D.dst (f z),D.dst y,[true],c])).bind _=_
  rw [L.actH _ _ true c hc,PMF.pure_bind,call_law _ _ _ _ (by simp [sizes,L.srcLen,L.dstLen,ht,hc])]
  simpa [outputPair,eval,div_eq_mul_inv] using GQTape.compare_run K.target (D.dst (f z/y^(value c))) t (by simp [L.dstLen]) ht.le
def shape (K : Kit) (t z : W) := t.length=K.target ∧ z.length=K.group
include L
open Classical in
theorem check (pw : W) (y : H) (t c z : W) (hc : c.length=K.challenge) :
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
      rw [go,if_pos rfl,core L pw y t c a ht hc]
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
end Foundations.HomSigmaTape
