import Definitions.Def_Foundations_Impl_PRPSwitch

open SigabaNeo Foundations

theorem Foundations.PRPSwitch.switching_lemma_spec (p : BlockCipher.Params) (impl : Impl BlockCipher.sig) (A : Machine 1)
    (w : List Bool) :
    |(|outputsOne (PRPSwitch.game p.blockLen (BlockCipher.realPerm p impl) A w) -
          outputsOne (PRPSwitch.game p.blockLen (PRPSwitch.permLaw p.blockLen) A w)| -
        |outputsOne (PRPSwitch.game p.blockLen (BlockCipher.realPerm p impl) A w) -
          outputsOne (PRPSwitch.game p.blockLen (PRPSwitch.funLaw p.blockLen) A w)|)| ≤
      (A.time.choose 2 : ℝ) / 2 ^ p.blockLen := by
  sorry
