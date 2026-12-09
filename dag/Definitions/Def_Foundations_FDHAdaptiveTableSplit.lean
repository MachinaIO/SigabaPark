import Definitions.Def_Foundations_FDHGeneratedKeyGame
import CslibFrontier.Probability.Product.Split

/-! # Independent signing coordinates and auxiliary public hash coordinates
The eager random function splits into two independent products. Sampling
the auxiliary table first permits replay of a fixed native adversary
through arbitrary off-domain queries without conditioning the FDH table. -/
namespace Foundations.FDHAdaptiveTableSplit
open SigabaNeo Cslib ROM FDHWholeOracle FDHGeneratedKeyGame FDHSignatureExperiment

variable {h : ROM.Params}
abbrev Row := Address h.maxInput
abbrev Cell := BitString h.outLen
noncomputable def merge (P : Row (h:=h) → Prop) [DecidablePred P]
    (inside : (a : {a // P a}) → Cell (h:=h)) (outside : (a : {a // ¬P a}) → Cell (h:=h)) : Values h :=
  (Equiv.piEquivPiSubtypeProd P (fun _ => Cell (h:=h))).symm (inside,outside)

theorem splitLaw {α : Type} (P : Row (h:=h) → Prop) [DecidablePred P] (K : Values h → PMF α) :
    (Probability.PMF.pi (fun _ : Row (h:=h) => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind K =
      (Probability.PMF.pi (fun _ : {a // ¬P a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind fun outside =>
      (Probability.PMF.pi (fun _ : {a // P a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind fun inside =>
      K (merge P inside outside) := by
  let e := Equiv.piEquivPiSubtypeProd P (fun _ => Cell (h:=h))
  let d := fun _ : Row (h:=h) => Probability.PMF.uniformOfFintype (Cell (h:=h))
  have law := congrArg (fun μ => μ.bind (fun z => K (e.symm z)))
    (Probability.PMF.pi_map_piEquivPiSubtypeProd P d)
  simp only [PMF.bind_map,PMF.bind_bind,Function.comp_apply,Function.comp_def] at law
  change ((Probability.PMF.pi d).bind fun x => K (e.symm (e x))) = _ at law
  simp only [Equiv.symm_apply_apply] at law
  rw [PMF.bind_comm]
  exact law

theorem signature (p : Signature.Params) (i : ROMSignature.Implementation) (lim : Option ℕ)
    (A : Machine 2) (P : Row (h:=h) → Prop) [DecidablePred P] :
    ROMSignature.forgeExp h p i lim A =
      (Probability.PMF.pi (fun _ : {a // ¬P a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind fun outside =>
      (Probability.PMF.pi (fun _ : {a // P a} => Probability.PMF.uniformOfFintype (Cell (h:=h)))).bind fun inside =>
      let f := merge P inside outside
      (eval h f (keys i p)).bind fun k =>
        (A.runWith (channel h f i p lim k.2) (encodeTuple [Signature.paramsWord p,k.1]) []).bind (outcome h f p i k.1) := by
  rw [generated]
  exact splitLaw P _
end Foundations.FDHAdaptiveTableSplit
