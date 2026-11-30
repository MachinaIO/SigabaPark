import Definitions.Def_Foundations_CMACTwoBlock

/-! Two-point reprogramming for a fixed nonzero first CMAC block. -/
namespace Foundations.CMACPrefixPair
open SigabaNeo Cslib EncodedPRF HashComposeTrace PrefixCBCExpansion
open CMACOneBlockSecurity (zero_iff)
abbrev B (n : ℕ) := Block n
def tag {n : ℕ} (z : B n) (d : B n → B n) (g : B n → B n) (x : B n) := g (x+(g z+d (g 0)))
def patch {n : ℕ} (z k s t : B n) (f : B n → B n) (x : B n) :=
  if x+k=z then t else if x+k=0 then s else f x

theorem distribution {n : ℕ} (z : B n) (hz : z≠0) (d : B n → B n) :
    let U := Probability.PMF.uniformOfFintype (B n → B n)
    let S := Probability.PMF.uniformOfFintype (B n)
    U.map (tag z d)=S.bind fun s => U.bind fun f => S.map fun t => patch z (t+d s) s t f := by
  classical
  let U := Probability.PMF.uniformOfFintype (B n → B n)
  let S := Probability.PMF.uniformOfFintype (B n)
  have repl (v : B n) (H : (B n → B n) → (B n → B n)) :
      U.map H = S.bind fun b => U.map fun f => H (Function.update f v b) := by
    have h := congrArg (PMF.map H) (Probability.PMF.uniformOfFintype_update (γ:=B n) v)
    simpa only [PMF.map_bind,PMF.map_comp,Function.comp_def] using h.symm
  change U.map _=S.bind _
  rw [repl z]
  have iter (t : B n) := repl 0 (fun f => tag z d (Function.update f z t))
  simp_rw [iter]
  rw [PMF.bind_comm S S]
  apply congrArg (PMF.bind S)
  funext s
  change (S.bind fun t => U.map _) = _
  conv_rhs => simp only [←PMF.bind_pure_comp];rw [PMF.bind_comm]
  apply congrArg (PMF.bind S)
  funext t
  let e := (Equiv.addRight (t+d s)).toEmbedding
  have transport := Probability.PMF.uniformOfFintype_pi_map_comp_embedding (α:=B n) e
  have eq (f : B n → B n) :
      tag z d (Function.update (Function.update f 0 s) z t)=patch z (t+d s) s t (f ∘ e) := by
    funext x
    unfold tag patch
    simp only [Function.update_self,Function.update_of_ne hz.symm,Function.update_apply]
    split <;> rename_i h
    · simp [h]
    · split <;> simp_all [e,Function.comp_def,add_assoc]
  simp_rw [eq]
  change U.map (fun f => patch z (t+d s) s t (f ∘ e)) = _
  calc _ = (U.map (fun f => f ∘ e)).map (patch z (t+d s) s t) := by rw [PMF.map_comp];rfl
       _ = _ := (congrArg (PMF.map (patch z (t+d s) s t)) transport).trans (PMF.bind_pure_comp ..).symm

theorem point {n : ℕ} (z s : B n) (d : B n → B n) (a : Tree (B n) (B n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (B n → B n)
    let S := Probability.PMF.uniformOfFintype (B n)
    |prob (U.bind fun f => S.map fun t => (transcript (patch z (t+d s) s t f) a).1) (·=true) -
      prob (U.map fun f => (transcript f a).1) (·=true)|≤2*(Q:ℝ)/2^n := by
  classical
  dsimp only
  rw [CarterWegman.prob_true,CarterWegman.prob_true,←PMF.bind_pure_comp]
  apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
  intro f
  let T := ((record f a).2.map Prod.fst).toFinset
  let bad := T.image (fun x => x+d s) ∪ T.image (fun x => x+d s+z)
  have cap : T.card≤Q := by
    have lim := limit f
    rw [←erases] at lim
    exact (List.toFinset_card_le _).trans (by simpa using lim)
  have size : bad.card≤Q+Q := (Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_image_le.trans cap) (Finset.card_image_le.trans cap))
  have cancel (u v k : B n) (h : u+v=k) : v=u+k := by
    rw [←h,←add_assoc,(zero_iff u u).mpr rfl,zero_add]
  have agree (t : B n) (ht : t ∉ bad) :
      (transcript (patch z (t+d s) s t f) a).1=(transcript f a).1 := by
    have r := (record_eq f (patch z (t+d s) s t f) a).2 (by
      intro x hx
      have mem : x ∈ T := by simpa [T] using hx
      have avoid (v : B n) (h : x+(t+d s)=v) : t=x+d s+v := by
        have eq : (x+d s)+t=v := by simpa [add_assoc,add_left_comm,add_comm] using h
        exact cancel _ _ _ eq
      have h0 : x+(t+d s)≠0 := by
        intro h;apply ht;apply Finset.mem_union_left;exact Finset.mem_image.mpr ⟨x,mem,by simpa using (avoid 0 h).symm⟩
      have hz : x+(t+d s)≠z := by
        intro h;apply ht;apply Finset.mem_union_right;exact Finset.mem_image.mpr ⟨x,mem,(avoid z h).symm⟩
      simp [patch,h0,hz])
    simpa only [←erases,r]
  have h := CMACSeedPoint.count _ (fun _ => (transcript f a).1) bad agree
  dsimp only at h
  have hc : (Probability.PMF.uniformOfFintype (B n)).map (fun _ => (transcript f a).1)=PMF.pure (transcript f a).1 := PMF.map_const ..
  rw [CarterWegman.prob_true,CarterWegman.prob_true,hc] at h
  apply h.trans
  rw [BitString.card,Nat.cast_pow,Nat.cast_ofNat,two_mul]
  exact div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)
end Foundations.CMACPrefixPair
