import Definitions.Def_Foundations_CMACGeneralReduction

/-! # Single-key hidden-seed security for a possibly many-to-one address mask -/
namespace Foundations.CMACSeedFibres
open SigabaNeo Cslib EncodedPRF HashComposeTrace PrefixCBCExpansion
open CMACSeedPoint (patched count)
open CMACOneBlockSecurity (tag test trace zero_iff)
theorem point {n : ℕ} (d : Block n → Block n) (D : ℕ)
    (bound : ∀ x,(Finset.univ.filter (fun s => d s=x)).card≤D) (a : Tree (Block n) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let S := Probability.PMF.uniformOfFintype (Block n)
    |prob (U.bind fun f => S.map fun s => (transcript (patched d s f) a).1) (·=true) -
      prob (U.map fun f => (transcript f a).1) (·=true)| ≤ ((Q*D:ℕ):ℝ)/2^n := by
  classical
  dsimp only
  rw [CarterWegman.prob_true,CarterWegman.prob_true,←PMF.bind_pure_comp]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
  intro f
  let T := ((record f a).2.map Prod.fst).toFinset
  let bad := T.biUnion (fun x => Finset.univ.filter (fun s => d s=x))
  let S := Probability.PMF.uniformOfFintype (Block n)
  have eq (s : Block n) (hs : s ∉ bad) :
      (transcript (patched d s f) a).1=(transcript f a).1 := by
    have miss : d s ∉ T := fun h => hs (Finset.mem_biUnion.mpr ⟨d s,h,by simp⟩)
    have r := (record_eq f (patched d s f) a).2 (by
      intro z hz
      have ne : z ≠ d s := fun e => miss (by simpa [T,←e] using hz)
      simp [patched,ne])
    simpa only [←erases,r]
  have h := count (fun s => (transcript (patched d s f) a).1) (fun _ => (transcript f a).1) bad eq
  have cap : T.card≤Q := by
    have lim := limit f
    rw [←erases] at lim
    simpa [T] using (List.toFinset_card_le ((record f a).2.map Prod.fst)).trans (by simpa using lim)
  have size : bad.card≤Q*D := (Finset.card_biUnion_le_card_mul T (fun x => Finset.univ.filter (fun s => d s=x)) D (fun x _ => bound x)).trans (Nat.mul_le_mul_right _ cap)
  dsimp only at h
  rw [CarterWegman.prob_true,CarterWegman.prob_true] at h
  have hc : S.map (fun _ => (transcript f a).1)=PMF.pure (transcript f a).1 := PMF.map_const ..
  change |_ - ((S.map (fun _ => (transcript f a).1)) true).toReal| ≤ _ at h
  rw [hc] at h
  exact h.trans (by rw [BitString.card,Nat.cast_pow,Nat.cast_ofNat];gcongr)

theorem distribution {n : ℕ} (d : Block n → Block n) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let S := Probability.PMF.uniformOfFintype (Block n)
    U.map (tag d) = U.bind (fun f => S.map fun s => patched d s f) := by
  classical
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let S := Probability.PMF.uniformOfFintype (Block n)
  have h (s : Block n) : U.map (fun f => tag d (Function.update f 0 s)) = U.map (patched d s) := by
    let add : Block n ↪ Block n := (Equiv.addRight (d s)).toEmbedding
    have transport := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α:=Block n) add
    have eq (f : Block n → Block n) : tag d (Function.update f 0 s)=patched d s (f ∘ add) := by
      funext x
      by_cases hx : x=d s
      · simp [tag,patched,hx,(zero_iff (d s) (d s)).2 rfl]
      · simp [tag,patched,hx,Function.update_of_ne ((zero_iff x (d s)).not.mpr hx),add,Function.comp_def]
    calc _ = U.map (fun f => patched d s (f ∘ add)) := congrArg (fun F => U.map F) (funext eq)
         _ = (U.map (fun f => f ∘ add)).map (patched d s) := by rw [PMF.map_comp];rfl
         _ = _ := congrArg (PMF.map (patched d s)) transport
  change U.map _ = U.bind _
  have first := congrArg (PMF.map (tag d)) (Probability.PMF.uniformOfFintype_update (γ:=Block n) (0:Block n))
  calc _ = S.bind (fun s => U.map (fun f => tag d (Function.update f 0 s))) := by
           simpa only [PMF.map_bind,PMF.map_comp,Function.comp_def] using first.symm
       _ = S.bind (fun s => U.map (patched d s)) := congrArg (PMF.bind S) (funext h)
       _ = _ := by simp only [← PMF.bind_pure_comp];exact PMF.bind_comm ..

theorem security (n Q : ℕ) (d : Block n → Block n) (D : ℕ)
    (bound : ∀ x,(Finset.univ.filter (fun s => d s=x)).card≤D) (F : PMF (Block n → Block n))
    (a : Tree (Block n) (Block n)) (limit : ∀ f,(transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
    (∀ g,(transcript g (test d a)).2.length ≤ Q+1) ∧
      |win (F.map (tag d)) a - win U a| ≤
        |win F (test d a) - win U (test d a)| + ((Q*D:ℕ):ℝ)/2^n := by
  let U := Probability.PMF.uniformOfFintype (Block n → Block n)
  let win := fun (H : PMF (Block n → Block n)) t => prob (H.map fun f => (transcript f t).1) (·=true)
  have eq (H : PMF (Block n → Block n)) : win (H.map (tag d)) a=win H (test d a) := by
    simp only [win,PMF.map_comp,Function.comp_def,(trace d a _).1]
  have point := point d D bound a Q limit
  dsimp only at point
  have gap : |win (U.map (tag d)) a-win U a| ≤ ((Q*D:ℕ):ℝ)/2^n := by
    unfold win
    rw [distribution,PMF.map_bind]
    simpa only [PMF.map_comp,Function.comp_def,U] using point
  change (∀ g,(transcript g (test d a)).2.length ≤ Q+1) ∧ |win (F.map (tag d)) a-win U a| ≤ _
  refine ⟨fun g => (trace d a g).2.le.trans (Nat.succ_le_succ (limit _)),?_⟩
  rw [eq F]
  rw [eq U] at gap
  exact (abs_sub_le _ _ _).trans (add_le_add_right gap _)

end Foundations.CMACSeedFibres
