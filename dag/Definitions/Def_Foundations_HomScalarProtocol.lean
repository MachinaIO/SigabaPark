import Definitions.Def_Foundations_HomScalarOps
import Definitions.Def_Foundations_HomSigmaProtocol
/-! # Correctness, special soundness and fixed-challenge simulation for preimages
Boneh–Shoup, Theorem 19.12. All five native entry points use the homomorphism
and group-operation implementations. The verifier covers arbitrary raw words. -/
set_option maxRecDepth 8192
namespace Foundations.HomScalarProtocol
open SigabaNeo SigabaNeo.Lattices.Algo Cslib SigmaProtocol HomSigmaTape
open RSATDF.MachAssembly HomScalarOps
variable {G H : Type} [CommGroup G] [CommGroup H] {D : Encoding G H} {f : G →* H}
variable {K : Kit} {μ : PMF G} (L : Operations D f K μ)
noncomputable abbrev J (D : Encoding G H) (f : G →* H) (K : Kit) (p : Params) :=
  implementation K (paramsWord (relation D f) p).length
include L
theorem honest (p : Params) (x : G) (y : H) (c : W) (hc : c.length=K.challenge) :
    honestGiven (R:=relation D f) p (J D f K p) x y c=
      μ.map (fun r => (D.dst (f r),D.src (r*x^(value c)))) := by
  let P := paramsWord (relation D f) p
  have a : SigmaProtocol.commit (R:=relation D f) p (J D f K p) x y=μ.map fun r => (D.dst (f r),D.src r) :=
    out2_of_run_map _ _ _ _ _ _ _ rfl (first_run L P x y)
  have b (r : G) : SigmaProtocol.respond (R:=relation D f) p (J D f K p) x y (D.src r) c=
      PMF.pure (D.src (r*x^(value c))) := out1_of_run_pure _ _ _ _ _ rfl (second_run L P x y r c hc)
  rw [honestGiven,a,PMF.bind_map,←PMF.bind_pure_comp]
  congr 1;funext r;simp only [Function.comp_apply,b,PMF.pure_map]
theorem simulated (p : Params) (y : H) (c : W) (hc : c.length=K.challenge) :
    SigmaProtocol.simulate (R:=relation D f) p (J D f K p) y c=
      μ.map fun z => (D.dst (f z/y^(value c)),D.src z) :=
  out2_of_run_map _ _ _ _ _ _ _ rfl (sim_run L _ y c hc)
omit L in
open Classical in
private theorem readVerdict (x : W) (sh ok : Prop) (no : ok → sh) (m : PMF W)
    (eq : m=PMF.pure (if sh then encodeTuple [[decide ok]] else [])) :
    (((m.map (decodeTuple 1)).map (fun a => a.getD 0 [])) [true]=1) ↔ ok := by
  classical
  subst m
  rw [PMF.pure_map,PMF.pure_map]
  by_cases a : sh
  · have dec := decodeTuple_encodeTuple [[decide ok]]
    change decodeTuple 1 _=_ at dec
    simp [a,dec,PMF.pure_apply]
  · have missing : ¬∃ xs : List W,xs.length=1 ∧ encodeTuple xs=[] := by
      rintro ⟨v,h,e⟩;have q := encodeTuple_injective (show encodeTuple v=encodeTuple [] from e)
      simp [q] at h
    have n : ¬ok := fun k => a (no k)
    simp [a,n,decodeTuple,missing,PMF.pure_apply]
omit L in
private theorem readAlg (U : Relation) (p : Params) (V : Impl sig) (y : U.Y) (t c z : W) :
    Accepting p V y t c z ↔ ((((V.machine Alg.verify).run (encodeTuple [paramsWord U p,U.encY y,t,c,z])).map (decodeTuple 1)).map (fun a => a.getD 0 [])) [true]=1 := Iff.rfl
theorem accepts (p : Params) (y : H) (t c z : W) (hc : c.length=K.challenge) :
    Accepting (R:=relation D f) p (J D f K p) y t c z ↔ Valid D f y t c z := by
  classical
  let P := paramsWord (relation D f) p
  have raw := GQIDAlgorithms.fixed_run _ _ _ (check_run L P y t c z hc)
  have entry : (J D f K p).machine Alg.verify=GQIDAlgorithms.fixed (HomSigmaTape.verify K P.length) := by
    simp only [J,implementation,Alg.verify,Matrix.cons_val,Fin.isValue,P]
  rw [readAlg,entry]
  exact readVerdict [] _ _ (fun ⟨a,ha,ht⟩ => ⟨ht ▸ L.dstLen _,ha ▸ L.srcLen _⟩) _ raw
theorem correct (p : Params) (h : p.chalLen=K.challenge) : Correct (relation D f) p (J D f K p) := by
  intro x y rel c hc v hv
  change f x=y at rel;subst y
  have len := hc.trans h
  rw [honest L p _ _ _ len,PMF.mem_support_map_iff] at hv
  obtain ⟨a,_,rfl⟩ := hv
  apply (accepts L p _ _ _ _ len).mpr
  exact ⟨_,rfl,by simp⟩
theorem simAccepts (p : Params) (h : p.chalLen=K.challenge) : SimAccepting (relation D f) p (J D f K p) := by
  intro y c hc v hv
  have len := hc.trans h
  rw [simulated L p _ _ len,PMF.mem_support_map_iff] at hv
  obtain ⟨a,_,rfl⟩ := hv
  exact (accepts L p _ _ _ _ len).mpr ⟨a,rfl,rfl⟩
theorem perfect [Fintype G] (p : Params) (h : p.chalLen=K.challenge) (coins : μ=Probability.PMF.uniformOfFintype G) :
    SpecialHVZK (relation D f) p (J D f K p) := by
  refine ⟨simAccepts L p h,?_⟩
  intro x y rel c hc
  change f x=y at rel;subst y
  rw [simulated L _ _ _ (hc.trans h),honest L _ _ _ _ (hc.trans h),coins]
  simpa [PMF.map_comp,Function.comp_def,PreimageSigma.simPair,PreimageSigma.response] using congrArg
    (PMF.map (fun a : H × G => (D.dst a.1,D.src a.2))) (PreimageSigma.simulate f x (value c))
omit L in
theorem sound [Fintype G] [Fintype H] (O : HomScalarExtraction.Ops) (p : Params) (h : p.chalLen=O.challenge)
    (L : Operations D f (HomScalarExtraction.kit O (Nat.card H)) μ)
    (least : 2^O.challenge≤(Nat.card G*Nat.card H).minFac) :
    SpecialSound (relation D f) p (J D f (HomScalarExtraction.kit O (Nat.card H)) p) := by
  intro y t c z d z' hc hd ne acc acc' out ho
  have lc := hc.trans h
  have ld := hd.trans h
  obtain ⟨a,rfl,ha⟩ := (accepts L p _ _ _ _ lc).mp acc
  obtain ⟨b,rfl,hb⟩ := (accepts L p _ _ _ _ ld).mp acc'
  let t₀ := f a/y^(value c)
  have eq : t₀=f b/y^(value d) := D.dst.injective (ha.trans hb.symm)
  have aok : PreimageSigma.Accept f y t₀ (value c) a := (div_eq_iff_eq_mul).mp rfl
  have bok : PreimageSigma.Accept f y t₀ (value d) b := (div_eq_iff_eq_mul).mp eq.symm
  have ops : HomScalarExtraction.GroupLaws D O (Nat.card H) :=
    ⟨L.srcLen,L.dstLen,L.one,L.divide,fun a b sign bits len => L.actG a b sign bits (.inr len)⟩
  obtain ⟨x,root,raw⟩ := HomScalarExtraction.extract_root D f O ops (paramsWord (relation D f) p) t c d y t₀ a b
    (ha ▸ L.dstLen _) lc ld ne least aok bok
  have get := GQIDAlgorithms.fixed_run _ _ _ raw
  have law : SigmaProtocol.extract (R:=relation D f) p (J D f (HomScalarExtraction.kit O (Nat.card H)) p) y t c (D.src a) d (D.src b)=PMF.pure (D.src x) :=
    out1_of_run_pure _ _ _ _ _ rfl get
  rw [law,PMF.mem_support_pure_iff] at ho
  exact ⟨x,ho.symm,root⟩
end Foundations.HomScalarProtocol
