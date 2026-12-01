import Definitions.Def_Foundations_BonehFranklinKDFHybrid
import Definitions.Def_Foundations_BonehBoyenHeaderHybrid

/-! # Element-only rejection simulation for the selective KDF hybrid
A product-domain KDF challenge supplies an independently uniform pair of
twist elements. Fix the setup shift κ, multiply the first element by κ,
and compare its encoding to the second. Conditional on this test, the
header distribution is exact, including the zero header. The accepted
subdistribution has mass 1/q. This is a lossy embedding of the ordinary
KDF game, not a tight KDF bound.
-/
namespace Foundations.BonehBoyen.SelectiveKDF
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Pairing PuncturedPoints
open scoped ENNReal

def X (P : CP) (s : F P × F P) := encodeTuple [P.val.g2 s.1.val,P.val.g2 s.2.val]
def Y (P : CP) (v : F P) := P.val.gt v.val
def params (P : CP) (H k : ℕ) : KDF.Params :=
  ⟨H,Finset.univ.image (X P),Finset.univ.image (Y P),Finset.univ_nonempty.image _,Finset.univ_nonempty.image _,k⟩

/-- All exponents in this responder belong to its own setup or extraction
coins. The two challenge elements are supplied as words. -/
noncomputable def responder (P : CP) (p : IBE.Params) (E : Selective.Components)
    (decode : Word → Option (F P)) (κ a w : F P) (x y key : Word) (bit : Bool)
    (q : Fin 3 × Word) (s : Option (F P × Bool)) : PMF (Word × Option (F P × Bool)) :=
  match s with
  | none =>
    if q.1=IBE.selSelectOp ∧ IBE.IsId p q.2 then match decode q.2 with
      | some i => PMF.pure (encodeTuple [P.val.g2 a.val,P.val.g2 (κ-a*i).val,P.val.gt w.val],some (i,false))
      | none => PMF.pure ([],none)
    else PMF.pure ([],none)
  | some (i,used) =>
    if q.1=IBE.selKeyOp then match decode q.2 with
      | some j => if IBE.IsId p q.2 ∧ j≠i then
          (Probability.PMF.uniformOfFintype (F P)).map fun t =>
            (encodeTuple [P.val.g1 (w+(a*(j-i)+κ)*t).val,P.val.g1 t.val],s)
        else PMF.pure ([],s)
      | none => PMF.pure ([],s)
    else if q.1=IBE.selEncOp then match decodeArgs 2 q.2 with
      | some [m,n] => if !used ∧ IBE.IsMsg p m ∧ IBE.IsMsg p n ∧ m.length=n.length then
          (Cipher.enc E.cp E.cipher key (if bit then n else m)).map fun ct =>
            (encodeTuple [x,y,ct],some (i,true))
        else PMF.pure ([],s)
      | _ => PMF.pure ([],s)
    else PMF.pure ([],s)

noncomputable def client (P : CP) (p : IBE.Params) (E : Selective.Components)
    (decode : Word → Option (F P)) (κ : F P) (bit : Bool) (A : Machine 3) (x y key : Word) :=
  let U := Probability.PMF.uniformOfFintype (F P)
  U.bind fun a => U.bind fun w =>
    A.runWith (responder P p E decode κ a w x y key bit) (IBE.paramsWord p) none

noncomputable def onTicket {α : Type} (test : Word → Word → PMF Bool) (run : Word → Word → Word → PMF α)
    (ticket : Word) : PMF (Option α) :=
  match decodeArgs 3 ticket with
  | some [_,xy,k] => match decodeArgs 2 xy with
    | some [x,y] => (test x y).bind fun ok => if ok then (run x y k).map some else PMF.pure none
    | _ => PMF.pure none
  | _ => PMF.pure none

noncomputable def keyLaw (P : CP) (H k : ℕ) (I : Impl KDF.sig) (fake : Bool) (r s : F P) :=
  (Probability.PMF.uniformOfFintype (F P)).bind fun z =>
    if fake then uniformWord k else KDF.eval (params P H k) I (X P (r,s)) (Y P z)

noncomputable def matched {α : Type} (P : CP) (H k : ℕ) (I : Impl KDF.sig) (fake : Bool)
    (κ : F P) (run : Word → Word → Word → PMF α) :=
  (Probability.PMF.uniformOfFintype (F P)).bind fun r =>
    (keyLaw P H k I fake r (κ*r)).bind (run (P.val.g2 r.val) (P.val.g2 (κ*r).val))

theorem parsed {α : Type} (test : Word → Word → PMF Bool) (run : Word → Word → Word → PMF α)
    (hdr x y k : Word) :
    onTicket test run (encodeTuple [hdr,encodeTuple [x,y],k]) =
      ((test x y).bind fun ok => if ok then (run x y k).map some else PMF.pure none) := by
  unfold onTicket
  rw [show decodeArgs 3 (encodeTuple [hdr,encodeTuple [x,y],k])=some [hdr,encodeTuple [x,y],k] from CPACipher.decodeArgs_encodeTuple [hdr,encodeTuple [x,y],k]]
  dsimp only
  rw [show decodeArgs 2 (encodeTuple [x,y])=some [x,y] from CPACipher.decodeArgs_encodeTuple [x,y]]

theorem challenge (P : CP) (H k : ℕ) (I : Impl KDF.sig) (fake : Bool)
    (ix : Function.Injective (X P)) (iy : Function.Injective (Y P)) :
    KDF.challenge (params P H k) I fake =
    (Probability.PMF.uniformOfFintype (F P)).bind (fun r =>
      (Probability.PMF.uniformOfFintype (F P)).bind (fun s =>
        (keyLaw P H k I fake r s).map (fun key => encodeTuple [KDF.paramsWord (params P H k),X P (r,s),key]))) := by
  let p := params P H k
  have hx : KDF.uniformX p=(Probability.PMF.uniformOfFintype (F P × F P)).map (X P) :=
    ElGamal.uniformOfFinset_image _ ix _
  have hy : KDF.uniformY p=(Probability.PMF.uniformOfFintype (F P)).map (Y P) :=
    ElGamal.uniformOfFinset_image _ iy _
  have pair := Probability.PMF.uniformOfFintype_bind_map (fun r s : F P => (r,s))
  have eq := pair.trans (PMF.map_id _)
  change KDF.challenge p I fake=_
  simp only [KDF.challenge,hx,hy,←eq,PMF.bind_map,PMF.bind_bind,keyLaw,PMF.map_bind,PMF.map,Function.comp_def,PMF.pure_bind]
  rfl

theorem mass {α : Type} (P : CP) (H k : ℕ) (I : Impl KDF.sig) (fake : Bool)
    (ix : Function.Injective (X P)) (iy : Function.Injective (Y P)) (κ : F P)
    (test : Word → Word → PMF Bool)
    (checked : ∀ r s : F P, test (P.val.g2 r.val) (P.val.g2 s.val)=PMF.pure (decide (s=κ*r)))
    (run : Word → Word → Word → PMF α) (out : α) :
    ((KDF.challenge (params P H k) I fake).bind (onTicket test run)) (some out) =
      (P.val.q : ℝ≥0∞)⁻¹ * matched P H k I fake κ run out := by
  classical
  rw [challenge P H k I fake ix iy,PMF.bind_bind]
  simp_rw [PMF.bind_bind,PMF.bind_map]
  simp only [Function.comp_def,X,parsed,checked,PMF.pure_bind,decide_eq_true_eq]
  let U := Probability.PMF.uniformOfFintype (F P)
  have inner (r s : F P) :
      ((keyLaw P H k I fake r s).bind fun key =>
        if s=κ*r then (run (P.val.g2 r.val) (P.val.g2 s.val) key).map some else PMF.pure none) (some out) =
      if s=κ*r then ((keyLaw P H k I fake r (κ*r)).bind (run (P.val.g2 r.val) (P.val.g2 (κ*r).val))) out else 0 := by
    split_ifs with e
    · subst s
      rw [←PMF.map_bind]
      simp [PMF.map_apply]
    · simp
  rw [PMF.bind_apply,matched,PMF.bind_apply,←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro r
  rw [PMF.bind_apply]
  simp only [inner,Probability.PMF.uniformOfFintype_apply,ZMod.card,mul_ite,mul_zero,tsum_ite_eq']
  simp
end Foundations.BonehBoyen.SelectiveKDF
