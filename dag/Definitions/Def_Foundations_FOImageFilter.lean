import Definitions.Def_Foundations_HybridROMExtraction
/-! # FO image-oracle simulation on public queries (Theorem 12.10, Games 2 and 3)
The simulated image oracle knows the challenge ciphertext and ciphertexts
obtained by publicly querying the coins oracle. It never uses the secret key.
Deleting the planted challenge coins leaves the probability of querying the
hidden message exactly unchanged. -/
namespace Foundations.FOImageFilter
open SigabaNeo Cslib ROM
abbrev Enc := Word → Word → Word

def remember (p : ROM.Params) (E : Enc) (w r : Word) (seen : List Word) :=
  if w.length ≤ p.maxInput then E w r :: seen else seen

noncomputable def filter (p : ROM.Params) (E : Enc) (challenge : Word)
    (H : Word → ROM.Game Word) (q : Fin 2 × Word) (s : List Word × ROM.State) :
    PMF (Word × List Word × ROM.State) :=
  if q.1=(1 : Fin 2) then (H q.2 s.2).map fun r => (r.1,remember p E q.2 r.1 s.1,r.2)
  else PMF.pure ([decide (q.2=challenge ∨ q.2∈s.1)],s)

private theorem logs (p : ROM.Params) (E : Enc) (c : Word) (H : Word → ROM.Game Word)
    (log : ∀ w s r,r∈(H w s).support → r.2.publicLog=w::s.publicLog)
    (q : Fin 2 × Word) (s : List Word × ROM.State) (r : Word × List Word × ROM.State)
    (hr : r∈(filter p E c H q s).support) :
    r.2.2.publicLog = if q.1=(1 : Fin 2) then q.2::s.2.publicLog else s.2.publicLog := by
  unfold filter at hr
  split at hr
  · rename_i h;obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    simpa [h] using log _ _ _ hv
  · rename_i h;rw [PMF.mem_support_pure_iff] at hr;subst r;simp [h]

theorem unplant (p : ROM.Params) (E : Enc) (x y c input : Word) (valid : x.length≤p.maxInput) (A : Machine 2) :
    let N := filter p E c (hash p true)
    prob (A.runWith N input ([],empty)) (fun r => x∈r.2.2.publicLog) =
      prob (A.runWith N input ([],install empty x y)) (fun r => x∈r.2.2.publicLog) := by
  intro N
  let O := filter p E c (override p x y)
  let bad := fun s : List Word × ROM.State => x∈s.2.publicLog
  have stepN := logs p E c _ (hash_logged p)
  have stepO := logs p E c _ (override_logged p x y)
  have agree : ProbOracleComp.IdenticalUntilBad N O bad := by
    apply OracleComp.IdenticalUntilBad.probOracleComp
    constructor
    · intro q s hs a t ht
      by_cases ch : q.1=(1 : Fin 2)
      · by_cases hit : q.2=x
        · have zeroN : N q s (a,t) = 0 := (PMF.apply_eq_zero_iff ..).mpr fun h =>
            ht (by simpa [bad,stepN q s (a,t) h,ch,hit] using
              (show x ∈ t.2.publicLog from by rw [show t.2.publicLog=_ from stepN q s (a,t) h];simp [ch,hit]))
          have zeroO : O q s (a,t) = 0 := (PMF.apply_eq_zero_iff ..).mpr fun h =>
            ht (by change x ∈ t.2.publicLog; rw [show t.2.publicLog=_ from stepO q s (a,t) h];simp [ch,hit])
          exact zeroN.trans zeroO.symm
        · simp [N,O,filter,override,ch,hit]
      · simp [N,O,filter,ch]
    · intro q s hs r hr
      change x ∈ r.2.2.publicLog
      rw [stepN q s r hr]; split
      · exact List.mem_cons_of_mem _ hs
      · exact hs
    · intro q s hs r hr
      change x ∈ r.2.2.publicLog
      rw [stepO q s r hr]; split
      · exact List.mem_cons_of_mem _ hs
      · exact hs
  let rep := fun s : List Word × ROM.State => (s.1,install s.2 x y)
  have repr (q) (s : List Word × ROM.State) : (O q s).map (fun r => (r.1,rep r.2)) = N q (rep s) := by
    by_cases ch : q.1=(1 : Fin 2)
    · simp only [O,N,filter,ch,if_true,rep,PMF.map_comp]
      rw [← override_rep p x y q.2 valid s.2,PMF.map_comp]
      rfl
    · simp [O,N,filter,ch,rep,PMF.map_comp,Function.comp_def]
  have proj := ProbOracleComp.runWith_map_state O N rep repr (A.machine.runOracle A.time input) ([],empty)
  have obs := congrArg (fun m : PMF (Word × List Word × ROM.State) =>
    m.toOuterMeasure {r | bad r.2}) proj
  rw [PMF.toOuterMeasure_map_apply] at obs
  have same : (A.runWith O input ([],empty)).toOuterMeasure {r | bad r.2} =
    (A.runWith N input ([],install empty x y)).toOuterMeasure {r | bad r.2} := obs
  exact congrArg ENNReal.toReal ((agree.bad_eq (A.machine.runOracle A.time input) ([],empty)).trans same)

end Foundations.FOImageFilter
