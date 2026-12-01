import Definitions.Def_Foundations_IBEClockedTape
/-! # Bit independence on unchallenged executions of the actual IBE machine -/
namespace Foundations.IBEUnchallenged
open SigabaNeo Cslib ROM IBEAdaptiveROM IBEClockedTape
variable (p : IBE.Params) (D : Domain p) (impl : SigabaNeo.Impl IBE.sig)
def issued (s : S) : Prop := s.1.challenged=true
private theorem flag (b : Bool) (keys : Word × Word) (seed : Word) (q : Fin 3 × Word) (s : S)
    (hs : issued s) (v : Word × S) (hv : v ∈ (serve p D impl b keys seed q s).support) : issued v.2 := by
  obtain ⟨ch,x⟩ := q
  induction ch using Fin.lastCases with
  | last =>
    simp only [serve,Fin.lastCases_last,PMF.mem_support_pure_iff] at hv
    subst v;exact hs
  | cast j =>
    simp only [serve,Fin.lastCases_castSucc] at hv
    split at hv
    · split at hv
      · rw [PMF.mem_support_map_iff] at hv
        obtain ⟨w,_,rfl⟩ := hv
        exact hs
      · rw [PMF.mem_support_pure_iff] at hv;subst v;exact hs
    · cases h : IBE.parseSS x with
      | none => simp [h] at hv;subst v;exact hs
      | some data =>
        obtain ⟨i,m,k,n⟩ := data
        have t : s.1.challenged=true := hs
        simp [h,t] at hv
        subst v;exact hs
private theorem step (keys : Word × Word) (seed : Word) (q : Fin 3 × Word) (s t : S) (w : Word)
    (ht : ¬issued t) : serve p D impl false keys seed q s (w,t)=serve p D impl true keys seed q s (w,t) := by
  obtain ⟨ch,x⟩ := q
  induction ch using Fin.lastCases with
  | last => rfl
  | cast j =>
    simp only [serve,Fin.lastCases_castSucc]
    split
    · rfl
    · cases h : IBE.parseSS x with
      | none => rfl
      | some data =>
        obtain ⟨i,m,k,n⟩ := data
        dsimp only
        split
        · have hz (msg : Word) : ((IBE.enc p impl keys.1 (read D.rom seed false i s.2).1 msg).map
              (fun ct => (ct,(({s.1 with targets := [i], challenged := true},(read D.rom seed false i s.2).2) : S)))) (w,t)=0 := by
            apply (PMF.apply_eq_zero_iff _ _).mpr
            intro mem
            rw [PMF.mem_support_map_iff] at mem
            obtain ⟨v,_,eq⟩ := mem
            exact ht (congrArg (fun r : Word × S => r.2.1.challenged) eq).symm
          exact (hz _).trans (hz _).symm
        · rfl
theorem coupled (keys : Word × Word) : ProbOracleComp.IdenticalUntilBad
    (online p D impl false keys) (online p D impl true keys) issued := by
  have absorb (b : Bool) (q : Fin 3 × Word) (s : S) (hs : issued s) (v : Word × S)
      (hv : v ∈ (online p D impl b keys q s).support) : issued v.2 := by
    rw [←local_law] at hv
    rw [PMF.mem_support_bind_iff] at hv
    obtain ⟨seed,_,h⟩ := hv
    exact flag p D impl b keys seed q s hs v h
  apply OracleComp.IdenticalUntilBad.probOracleComp
  refine ⟨?_,absorb false,absorb true⟩
  intro q s _ w t ht
  rw [←local_law,←local_law,PMF.bind_apply,PMF.bind_apply]
  exact tsum_congr fun seed => congrArg _ (step p D impl keys seed q s t w ht)
theorem equal (A : Machine 3) (w : Word) (t : S) (ht : ¬issued t) :
    IBEAdaptiveROM.experiment p D impl false A (w,t)=IBEAdaptiveROM.experiment p D impl true A (w,t) := by
  unfold IBEAdaptiveROM.experiment
  rw [PMF.bind_apply,PMF.bind_apply]
  apply tsum_congr
  intro keys
  exact congrArg _ ((coupled p D impl keys).run_apply (A.machine.runOracle A.time (encodeTuple [IBE.paramsWord p,keys.1])) ({},empty) w t ht)
end Foundations.IBEUnchallenged
