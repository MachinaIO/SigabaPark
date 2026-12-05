import Definitions.Def_Foundations_Impl_PRPSwitch

open SigabaNeo Foundations

theorem solution (p : BlockCipher.Params) (impl : Impl BlockCipher.sig) (A : Machine 1)
    (w : List Bool) :
    |(|outputsOne (PRPSwitch.game p.blockLen (BlockCipher.realPerm p impl) A w) -
          outputsOne (PRPSwitch.game p.blockLen (PRPSwitch.permLaw p.blockLen) A w)| -
        |outputsOne (PRPSwitch.game p.blockLen (BlockCipher.realPerm p impl) A w) -
          outputsOne (PRPSwitch.game p.blockLen (PRPSwitch.funLaw p.blockLen) A w)|)| ≤
      (A.time.choose 2 : ℝ) / 2 ^ p.blockLen :=
  PRPSwitch.switching_lemma p impl A w
