import Definitions.Def_Foundations_NonceCounterSchedule

open Foundations SigabaNeo Cslib Foundations.PRFOutputBlocks Foundations.NonceCounterSchedule

theorem solution (s : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (Q V L : ℕ) (hn : V*L ≤ 2^p.inLen) (v : Fin Q ↪ Fin V) (hf : PRF.WellFormed p I)
    (hs : PRF.Secure p I)
    (hbits : 2^s*Reduction.factor s p (Q*L) (schedule p.inLen Q V L hn v) ≤ 2^p.secBits) :
    let e := schedule p.inLen Q V L hn v
    let g := Generator.impl s p I (Q*L) e
    (∀ i j, ((BitString.equivFin p.inLen) (e (finProdFinEquiv (i,j)))).val = (v i).val*L+j.val) ∧
    PRG.cost g ≤ Generator.costBound s p I (Q*L) ∧ PRG.Secure (params s p (Q*L)) g ∧
    (∀ m : List Bool, m.length ≤ Q*L*p.outLen →
      ((PRF.idealFun p).bind fun f => collect p f (points e)).map (OTP.xorWord m) = uniformWord m.length) := by
  refine ⟨address p.inLen Q V L hn v, Generator.machine_cost .., Reduction.secure _ _ _ _ _ hf hs hbits, ?_⟩
  intro m hm
  rw [ideal_uniform,← PMF.bind_pure_comp]
  exact StreamCipher.uniformWord_bind_xorWord _ m hm
