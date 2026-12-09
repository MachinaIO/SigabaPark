import Definitions.Def_Foundations_DLHash_Post
import Definitions.Def_Foundations_DLHash_Machines

open SigabaNeo Foundations Foundations.SchnorrM Foundations.SchnorrM.SchnorrImpl

theorem solution : ∃ K : ℕ, ∀ P : DLog.ZpParams, P.Valid → ∃ M : Machine,
    M.cost ≤ K*(P.width+1)^4 ∧ ∀ γ : ℕ, ∀ a b : List Bool,
      a.length = 2*DLHash.sw P → b.length = 2*DLHash.sw P → a ≠ b →
      DLHash.digest P γ a = DLHash.digest P γ b →
      ∃ x < P.q, P.elt x = P.elt γ ∧ M.run (encodeTuple [a,b]) = PMF.pure (P.desc.encScalar x) := by
  refine ⟨8018*200^4 + 1038*3^42*70000^2,fun P hv => ⟨DLHashM.postM P,?_,?_⟩⟩
  · let X := P.width+1
    have hs := Sw_le hv
    have ha : DLHashM.AX P ≤ 100*X := by
      simp only [DLHashM.AX,DLHashM.setupX,SigabaNeo.Tape.Prog.pcount,pcount_setupC,pcount_rd,
        DLHashMach.pcount_moveN'',DHM.pcount_emitW,List.length_nil]
      have := len_pad P (Sw P)
      dsimp [X]; omega
    have hb : DLHashM.BX P ≤ 3*X := by
      simp only [DLHashM.BX,DLHashM.postX,DLHashMach.pcount_moveN'']; dsimp [X]; omega
    have hn : DLHashM.nX P ≤ 10*X := by unfold DLHashM.nX X; omega
    have hx : 1 ≤ X := by dsimp [X]; omega
    have hc := mach_cost_le (DLHashM.shape_X P) size_coreE (DLHashM.nX P) (200*X) (70000*X)
      (by omega) (by omega)
    change (DLHashM.postM P).cost ≤ _ at hc
    have h2 := Nat.pow_le_pow_right hx (show 2 ≤ 4 by decide)
    calc
      _ ≤ _ := hc
      _ = 8018*200^4*X^4 + 1038*3^42*70000^2*X^2 := by ring
      _ ≤ 8018*200^4*X^4 + 1038*3^42*70000^2*X^4 := by gcongr
      _ = _ := by rw [Nat.add_mul]
  · intro γ a b ha hb hn he
    obtain ⟨a0,a1,b0,b1,hd,hx,hy⟩ := DLHash.collision_dlog hv γ ha hb hn he
    exact ⟨_,hx,hy,DLHashM.postSpec hv a b ha hb a0 a1 b0 b1 hd⟩
