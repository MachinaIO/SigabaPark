import Definitions.Def_Foundations_ParallelMaskPrime

/-! # PMAC0 with independent inner and outer PRFs (Theorem 6.11)
A message is specified by its occupied positions. XOR is the sum in the
additive group of bit vectors. The two adaptive reductions have explicit
bounds on calls to their respective base oracles. -/
namespace Foundations.ParallelMACGame
open SigabaNeo Cslib EncodedPRF HashComposeTrace HashIndexedXor ParallelMaskPrime
abbrev Msg (p L : ℕ) := Fin L → Option (ZMod p)
abbrev Idx (p L : ℕ) := Fin L × ZMod p

noncomputable def hash {p L : ℕ} [NeZero p] {Y : Type} [AddCommGroup Y] (f : Idx p L → Y) (m : Msg p L) :=
  sumHom (positions m) f

noncomputable def expand {p L : ℕ} [NeZero p] {Y : Type} [AddCommGroup Y] (g : Y → Y) :
    Tree (Msg p L) Y → Tree (Idx p L) Y
  | .pure b => .pure b
  | .liftBind m cont => scan (fun v => expand g (cont (g v))) (positions m).toList 0

theorem expand_run {p L : ℕ} [NeZero p] {Y : Type} [AddCommGroup Y] (f : Idx p L → Y) (g : Y → Y)
    (a : Tree (Msg p L) Y) :
    let t := transcript f (expand g a)
    let u := transcript (g ∘ hash f) a
    t.1 = u.1 ∧ t.2.length ≤ u.2.length * L := by
  classical
  induction a with
  | pure => exact ⟨rfl,by change 0 ≤ 0 * L; simp⟩
  | liftBind m cont ih =>
    have h := ih (g (hash f m))
    have sum_eq : ((positions m).toList.map f).sum = hash f m := by
      simp [hash,sumHom]
    dsimp only
    rw [expand,scan_law,zero_add,sum_eq]
    refine ⟨h.1,?_⟩
    change ((positions m).toList ++ _).length ≤ (_+1)*L
    rw [List.length_append,Finset.length_toList,Nat.succ_mul]
    exact (Nat.add_le_add (position_count m) h.2).trans_eq (Nat.add_comm ..)

noncomputable def run {p L : ℕ} [NeZero p] {Y : Type} [AddCommGroup Y]
    (G : PMF (Y → Y)) (H : PMF (Idx p L → Y)) (a : Tree (Msg p L) Y) :=
  G.bind fun g => H.map fun f => (transcript f (expand g a)).1

noncomputable def masked {p L : ℕ} [Fact p.Prime] {Y : Type} (i : Fin L ↪ ZMod p) (F : PMF (ZMod p → Y)) :=
  (Probability.PMF.uniformOfFintype (ZMod p)).bind fun k => F.map (fun f => f ∘ offset i k)

theorem law {p L : ℕ} [NeZero p] {Y : Type} [AddCommGroup Y]
    (G : PMF (Y → Y)) (H : PMF (Idx p L → Y)) (a : Tree (Msg p L) Y) :
    run G H a = H.bind fun f => G.map (fun g => (transcript g (forward (hash f) a)).1) := by
  unfold run
  simp only [forward_trace,(expand_run ..).1,←PMF.bind_pure_comp,Function.comp_def]
  exact PMF.bind_comm ..

theorem security {p L : ℕ} [Fact p.Prime] {Y : Type} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (i : Fin L ↪ ZMod p) (F : PMF (ZMod p → Y)) (G : PMF (Y → Y))
    (a : Tree (Msg p L) Y) (Q : ℕ) (limit : ∀ f, (transcript f a).2.length ≤ Q) :
    let U := Probability.PMF.uniformOfFintype (ZMod p → Y)
    let V := Probability.PMF.uniformOfFintype (Y → Y)
    let R := Probability.PMF.uniformOfFintype (Msg p L → Y)
    let w := fun G' F' => prob (run G' (masked i F') a) (·=true)
    (∀ g f, (transcript f (expand g a)).2.length ≤ Q*L) ∧
    (∀ (f : Idx p L → Y) (g : Y → Y), (transcript g (forward (hash f) a)).2.length ≤ Q) ∧
    |w G F - prob (R.map fun f => (transcript f a).1) (·=true)| ≤
      |w G F - w V F| + |w V F - w V U| + ((Q*L).choose 2 : ℝ)/p + (Q.choose 2 : ℝ)/Fintype.card Y := by
  dsimp only
  have cap (g : Y → Y) (f : Idx p L → Y) : (transcript f (expand g a)).2.length ≤ Q*L :=
    (expand_run f g a).2.trans (Nat.mul_le_mul_right _ (limit _))
  refine ⟨cap,fun f g => by simpa [forward_trace] using limit (g ∘ hash f),?_⟩
  let U := Probability.PMF.uniformOfFintype (ZMod p → Y)
  let V := Probability.PMF.uniformOfFintype (Y → Y)
  let I := Probability.PMF.uniformOfFintype (Idx p L → Y)
  let R := Probability.PMF.uniformOfFintype (Msg p L → Y)
  let win := fun (g : PMF (Y → Y)) (h : PMF (Idx p L → Y)) => prob (run g h a) (·=true)
  let ideal := prob (R.map fun f => (transcript f a).1) (·=true)
  have offset_gap : |win V (masked i U) - win V I| ≤ ((Q*L).choose 2 : ℝ)/p := by
    unfold win run
    simp only [CarterWegman.prob_true]
    apply PRPSwitch.abs_bind_sub_le _ _ _ _ _ (by positivity)
    intro g
    have h := switch_bound i (expand g a) Q (fun f => by
      have eq := congrArg (fun z : Bool × List (Idx p L) => z.2.length) (erases f (expand g a))
      simpa using eq.trans_le (cap g f))
    simpa only [masked,PMF.map_bind,PMF.map_comp,Function.comp_def,CarterWegman.prob_true] using h
  have hash_gap : |win V I - ideal| ≤ (Q.choose 2 : ℝ)/Fintype.card Y := by
    unfold win
    rw [law];simp only [forward_trace]
    apply HashComposeHybrid.ideal_switch _ _ _ _ (by positivity)
    intro f
    have pair (u v : Msg p L) (ne : u≠v) : prob I (fun t => hash t u = hash t v) ≤ 1/(Fintype.card Y:ℝ) :=
      (ideal_probability u v ne).le
    apply (HashComposeSecurity.collision I hash _ pair _).trans
    rw [mul_one_div]
    gcongr
    have eq : (record f a).2.map Prod.fst = (transcript f a).2 := congrArg Prod.snd (erases f a)
    exact (List.toFinset_card_le _).trans (by rw [eq]; exact limit f)
  change |win G (masked i F) - ideal| ≤ _
  linarith [abs_sub_le (win G (masked i F)) (win V (masked i F)) ideal,
    abs_sub_le (win V (masked i F)) (win V (masked i U)) ideal,
    abs_sub_le (win V (masked i U)) (win V I) ideal]

end Foundations.ParallelMACGame
