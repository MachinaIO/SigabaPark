import Definitions.Def_Foundations_NMAC_FreshSim
import Definitions.Def_Foundations_NMAC_PairQueries
import Definitions.Def_Foundations_PRFMAC_TapeRed

/-! # The closed preparation machine of the NMAC collision finder

The machine runs the adversary with a private fresh-answer table, selects
two indices, and emits either two framed extended queries or the empty word.
Its cost bound has uniform constants. -/
namespace Foundations.NMAC.PairMachine
open SigabaNeo Cslib Foundations.HashSignU

noncomputable def prepLaw (s k n m s' : ℕ) (A : Machine 1) :=
  (mu2 s k n m s' A).bind fun z =>
    (NumberKit.expSampler (2^bits A) (bits A)).bind fun i =>
      (NumberKit.expSampler (2^bits A) (bits A)).map fun j => output n z.2 i j

theorem preparation : ∃ c e : ℕ, ∀ (s k n m s' : ℕ) (A : Machine 1) (Z : ℕ),
    1 ≤ Z → (PrefixFreePRF.paramsWord (pN s k n m s')).length ≤ Z →
    k ≤ Z → n ≤ Z → m ≤ Z → A.cost ≤ Z →
    ∃ M : Machine, (∀ w, M.run w = prepLaw s k n m s' A) ∧ M.cost ≤ c*Z^e := by
  obtain ⟨cs,es,hs⟩ := FreshTable.cost_uniform
  obtain ⟨cp,ep,hp⟩ := cost_uniform
  refine ⟨500000*cs*cp, (0+es)+ep,?_⟩
  intro s k n m s' A Z hZ hw hk hn hm ha
  let p := pN s k n m s'
  let w := PrefixFreePRF.paramsWord p
  obtain ⟨S,hS,hSc⟩ := FreshTable.simulation p w A
  refine ⟨S.andThenLin (machine n m A),?_,?_⟩
  · intro x
    rw [Machine.run_andThenLin,hS,PMF.bind_map]
    change (mu2 s k n m s' A).bind _ = _
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    exact run_machine s k n m s' A z hz
  · exact (Machine.cost_andThenLin_le_mul ..).trans
      (pb_mul (pb_mul (pc 500000) (hSc.trans (hs p w A Z hZ hw hn hm hk ha)))
        (hp n m A Z hZ hn hm ha))

noncomputable def compareWord (p : PrefixFreePRF.Params) (g : List (List Bool) → PMF (List Bool))
    (w : List Bool) : PMF (List Bool) :=
  match decodeArgs 2 w with
  | some [x,y] => (PrefixFreePRF.pfOracle p g (0,x) []).bind fun u =>
      (PrefixFreePRF.pfOracle p g (0,y) u.2).map fun v => [decide (u.1 = v.1)]
  | _ => PMF.pure [false]

theorem compare_preparation (s k n m s' : ℕ) (hn : 1 ≤ n) (A : Machine 1) (g) :
    (prepLaw s k n m s' A).bind (compareWord (p2 s k n m s') g) =
      colLaw s k n m s' (bits A) A g := by
  rw [prepLaw,PMF.bind_bind,colLaw]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  rw [PMF.bind_bind]
  congr 1
  funext i
  rw [PMF.bind_map]
  congr 1
  funext j
  rw [← pairExperiment_eq s k n m s' hn A z hz g i j]
  simp only [Function.comp_apply]
  unfold output pairExperiment
  split <;> rename_i hv
  · dsimp only [compareWord]
    rw [show ∀ x y, decodeArgs 2 (encodeTuple [x,y]) = some [x,y] from
      fun x y => PRFMAC.TapeRed.decodeArgs_encodeTuple [x,y]]
  · have hd : decodeArgs 2 [] = none := by
      cases eq : decodeArgs 2 [] with
      | none => rfl
      | some ws =>
        obtain ⟨x,y,_,h⟩ := PRFMAC.TapeRed.decodeArgs_two eq
        have hh := congrArg List.length h
        rw [PRFMAC.length_two] at hh
        simp at hh
    simp [compareWord,hd]

theorem red2_of_compare (s k n m s' : ℕ) (hn : 1 ≤ n) (A B : Machine 1) (M : Machine)
    (hM : M.run [] = prepLaw s k n m s' A)
    (hB : ∀ g : List (List Bool) → PMF (List Bool),
      (∀ xs, PrefixFreePRF.IsInput (p2 s k n m s') xs → ∀ y ∈ (g xs).support, y.length = k) →
      (B.runWith (PrefixFreePRF.pfOracle (p2 s k n m s') g)
        (PrefixFreePRF.paramsWord (p2 s k n m s')) []).map Prod.fst =
        (M.run []).bind (compareWord (p2 s k n m s') g)) :
    Red2LawB s k n m s' (bits A) A B := by
  intro g hg
  rw [hB g hg,hM,compare_preparation s k n m s' hn A g]

end Foundations.NMAC.PairMachine
