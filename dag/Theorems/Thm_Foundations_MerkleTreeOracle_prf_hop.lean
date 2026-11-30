import Definitions.Def_Foundations_MerkleTreeOracle

open Foundations Foundations.MerkleTreeOracle Cslib IndexedSignatureTree
variable {I K S W C Coins : Type}

theorem Foundations.MerkleTreeOracle.prf_hop (root : K × S) (gen : Coins → K × S)
    (tables : PMF (List I → Coins)) (serial : K → W) (sign : S → I → W → C)
    (A : ProbOracleComp (SignReply I W K C) Bool) :
    (tables.bind fun F => ProbOracleComp.runWith (oracle F)
      (ProbOracleComp.simulate (fun (q : W × List I) => answer gen serial sign q.1 [] root q.2) A) ()) =
    tables.bind fun F => ProbOracleComp.runWith (fun (q : W × List I) (st : Unit) =>
      PMF.pure (signPath (keys root gen F) serial sign q.1 [] q.2,st)) A () := by
  sorry
