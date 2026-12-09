import Definitions.Def_Foundations_RSARevealTableMachine

open Foundations Foundations.RSARevealTableMachine SigabaNeo

theorem Foundations.RSARevealTableMachine.joint_blinder_distribution (w e b T n y : ℕ) (marks : List Bool) (hn : 1<n) (hw : n<2^w) (hy : y<n) (hb : b<n) :
    ((sampler w e b T marks).run (RSABlinderTrial.input w n y)).map read =
      independent (marks.map fun m => RSARevealTrialLaw.trials (RSABlinderTrial.machine w e b)
        (argWord w n y m) T) := by
  sorry
