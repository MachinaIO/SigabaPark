import Definitions.Def_Foundations_MAC
import Definitions.Def_Foundations_HashAuthOneQuery

/-! # Verification queries up to the first accept (Theorem 6.1)
An accepted verification makes the native win flag permanent. Consequently its
reply can be replaced by rejection, even for an adaptive randomized machine. -/
namespace Foundations.VerificationReplay
open SigabaNeo Cslib
abbrev W := List Bool
abbrev Q := Fin 2 × W
abbrev Signed := List (W × W)
abbrev Pgm := ProbOracleComp (fun _ : Q => W) W
abbrev Step := Q → Signed → PMF (W × Signed × Bool)

noncomputable def step (p : MAC.Params) (I : Impl MAC.sig) (k : W) : Step :=
  fun q s => MAC.vqOracle p I k q (s,false)

noncomputable def oracle (next : Step) (deny : Bool) (q : Q) (s : Signed × Bool) :=
  (next q s.1).map fun z => (if deny && z.2.2 then encBit false else z.1,(z.2.1,s.2 || z.2.2))

theorem native (p : MAC.Params) (I : Impl MAC.sig) (k : W) :
    MAC.vqOracle p I k = oracle (step p I k) false := by
  funext q s
  unfold oracle step MAC.vqOracle
  split
  · split <;> simp [PMF.map_comp,Function.comp_def]
  · split
    · split <;> simp [PMF.map_comp,Function.comp_def]
    · simp

noncomputable def flag (next : Step) (d : Bool) (a : Pgm) (s : Signed) (b : Bool) :=
  (ProbOracleComp.runWith (oracle next d) a (s,b)).map fun z => z.2.2

theorem absorbing (next : Step) (d : Bool) (a : Pgm) (s : Signed) :
    flag next d a s true = PMF.pure true := by
  induction a using ProbOracleComp.induction generalizing s with
  | pure => simp [flag]
  | sample_bind n c ih =>
    unfold flag at *
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih,PMF.bind_const]
  | query_bind q c ih =>
    unfold flag at *
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,PMF.bind_map,
      PMF.map_bind,Function.comp_apply,Bool.true_or,ih,PMF.bind_const]

theorem replay (next : Step) (a : Pgm) (s : Signed) :
    flag next false a s false = flag next true a s false := by
  induction a using ProbOracleComp.induction generalizing s with
  | pure => rfl
  | sample_bind n c ih =>
    unfold flag at *
    simp only [ProbOracleComp.runWith_sample_bind,PMF.map_bind,ih]
  | query_bind q c ih =>
    unfold flag
    simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,oracle,PMF.bind_map,PMF.map_bind]
    apply congrArg (PMF.bind _)
    funext z
    obtain ⟨w,s',hit⟩ := z
    cases hit with
    | false => exact ih w s'
    | true => exact (absorbing next false (c w) s').trans (absorbing next true (c (encBit false)) s').symm

theorem law (p : MAC.Params) (I : Impl MAC.sig) (A : Machine 2) :
    MAC.vqExp p I A = (uniformWord p.keyLen).bind fun k =>
      (A.runWith (oracle (step p I k) true) (MAC.paramsWord p) ([],false)).map fun z => z.2.2 := by
  unfold MAC.vqExp
  apply congrArg (PMF.bind _)
  funext k
  rw [native]
  exact replay _ _ _

end Foundations.VerificationReplay
