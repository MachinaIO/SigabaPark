import Definitions.Def_Foundations_SealedTagIdealAssembly

/-! Theorem 9.3. Keep full pads only in the proof transcript and compare
the table-backed encryption transcript with independent pads. Terminal
verification uses an independent pad only when its IV is absent from the
actual list of admitted encryptions. -/
namespace Foundations.SealedTagTableTrials
open SigabaNeo Cslib Probability.PMF RandomNonceCollision SealedTagOneSignature SealedTagTrials
abbrev Pair := RandomNonceOnline.Pair
abbrev Reader (v k : ℕ) := Pair v k → Fin 1 × W → StateT (List Full) PMF W

noncomputable def saved {v k Q : ℕ} (R : Reader v k) (A : Machine 1) (w : W)
    (xs : Fin Q → Pair v k) :=
  (ProbOracleComp.runWith (OracleComp.withSampleList default R)
    (A.machine.runOracle A.time w) ([],List.ofFn xs)).map (fun r => (r.1,r.2.1))

noncomputable def online {v k : ℕ} (D : PMF (Pair v k)) (R : Reader v k) (A : Machine 1) (w : W) :=
  A.runWith (fun q s => D.bind fun z => R z q s) w []

theorem presample {v k : ℕ} (D : PMF (Pair v k)) (R : Reader v k) (A : Machine 1) (w : W) :
    (iid D A.time).bind (saved R A w) = online D R A w := by
  have h := (Turing.MultiTapePTM.query_bounds_runOracle A.machine A.time w).1.run_interpret_presample D default R []
  rw [PMF.bind_map] at h
  exact h

noncomputable def table {v k : ℕ} (R : Reader v k) (A : Machine 1) (w : W) :=
  (uniformOfFintype (PRF.Funs v k)).bind fun f =>
    online ((uniformOfFintype (BitString v)).map fun x => (x,f x)) R A w

theorem risk {v k : ℕ} (R : Reader v k) (A : Machine 1) (w : W)
    (test : W × List Full → PMF Bool) :
    |(((table R A w).bind test) true).toReal -
      (((online (uniformOfFintype (Pair v k)) R A w).bind test) true).toReal| ≤
        (A.time.choose 2 : ℝ)/2^v := by
  let obs := fun s : Nonces v A.time × Keys k A.time =>
    (saved R A w (RandomNonceOnline.zip s)).bind test
  have h := observe v k A.time obs
  have convert (D : PMF (Nonces v A.time × Keys k A.time)) :
      D.bind obs = (((D.map RandomNonceOnline.zip).bind (saved R A w)).bind test) := by
    simp [obs,PMF.bind_map,PMF.bind_bind]
  have real : (((joint v k A.time false).map RandomNonceOnline.zip).bind (saved R A w)) = table R A w := by
    rw [RandomNonceOnline.zip_real,PMF.bind_bind]
    simp only [presample,table]
  rw [convert,convert,real,RandomNonceOnline.zip_ideal,presample] at h
  exact h


noncomputable def read (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ) : Reader v n :=
  fun z q rows => if MAC.IsMsg p q.2 then (MAC.sign p I km q.2).map fun tag =>
    let r : Full := ⟨rows.length,q.2,tag,PRF.funWord z.1,PRF.funWord z.2⟩
    (packet r,r::rows)
  else PMF.pure ([],rows)

noncomputable def terminal (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n t : ℕ) (z : W × List Full) :=
  if (hit z.1 z.2).isSome then repeated p I km n t z.1 z.2
  else SealedTagIdealAssembly.fresh p I km v n t z.1 (z.2.map Full.iv)

noncomputable def tableTrial (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n t : ℕ) (A : Machine 1) (w : W) :=
  (table (read p I km v n) A w).bind (terminal p I km v n t)

theorem uniform (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n : ℕ) (A : Machine 1) (w : W) :
    online (uniformOfFintype (Pair v n)) (read p I km v n) A w=A.runWith (oracle p I km v n) w [] := by
  unfold online
  congr 1
  funext q s
  by_cases h : MAC.IsMsg p q.2 <;> simp [read,oracle,h]

theorem split_bound (p : MAC.Params) (I : Impl MAC.sig) (km : W) (v n t : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I km m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    let fresh := ((A.runWith (SealedTagIdealAssembly.publicOracle p v t) w []).bind fun z =>
      SealedTagIdealAssembly.fresh p I km v n t z.1 z.2) true
    ((tableTrial p I km v n t A w) true).toReal ≤ (A.time.choose 2:ℝ)/2^v +
      ((∑ j ∈ Finset.range A.time, macTrial p I km v n t j A w true) + fresh).toReal := by
  intro fresh
  have h := risk (read p I km v n) A w (terminal p I km v n t)
  rw [uniform] at h
  change |((tableTrial p I km v n t A w) true).toReal-
    (SealedTagIdealAssembly.ideal p I km v n t A w true).toReal|≤_ at h
  rw [SealedTagIdealAssembly.independent p I km v n t fits width A w] at h
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans h)

end Foundations.SealedTagTableTrials
