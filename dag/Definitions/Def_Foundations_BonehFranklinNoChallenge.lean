import Definitions.Def_Foundations_BonehFranklinCipherClient

/-! Runs which never accepted a challenge have identical joint output, IBE
state and random-oracle log under arbitrary challenge bits and components.
An accepted challenge sets the target list permanently to a pair. -/
namespace Foundations.BonehFranklin.NoChallenge
open SigabaNeo Cslib
open ROM (Word)
abbrev St := IBE.GameState × ROM.State
abbrev Trace := Word × St
def paired (s : IBE.GameState) := ∃ i j, s.targets=[i,j]

private theorem marked {α : Type} (D : PMF α) (f : α → Trace) (z : Trace)
    (hz : ¬paired z.2.1) (good : ∀ a, paired (f a).2.1) : (D.map f) z=0 := by
  apply (PMF.apply_eq_zero_iff ..).mpr
  intro mem
  obtain ⟨a,_,eq⟩ := (PMF.mem_support_map_iff ..).mp mem
  exact hz (eq ▸ good a)

private theorem hold (s : St) (w : Word) (hs : paired s.1) (z : Trace) (hz : ¬paired z.2.1) :
    (PMF.pure (w,s)) z=0 := by
  apply (PMF.apply_eq_zero_iff ..).mpr
  intro mem
  obtain rfl := (PMF.mem_support_pure_iff ..).mp mem
  exact hz hs

theorem localLaw (g : P) (p : IBE.Params) (C D : Components) (b c : Bool) (u a q s) (z : Trace)
    (hz : ¬paired z.2.1) :
    challenger g p C b u a q s z=challenger g p D c u a q s z ∧
    (paired s.1 → challenger g p C b u a q s z=0) := by
  by_cases pub : q.1=2
  · simp only [challenger,pub,ite_true,ROM.liftGame]
    exact ⟨True.intro,fun hs => marked _ _ _ hz (fun _ => hs)⟩
  by_cases ext : q.1=0
  · by_cases ok : IBE.IsId p q.2 ∧ q.2∉s.1.targets
    · simp only [challenger,if_neg pub,if_pos ext,if_pos ok]
      exact ⟨True.intro,fun hs => marked _ _ _ hz (fun _ => hs)⟩
    · simp only [challenger,if_neg pub,if_pos ext,if_neg ok]
      exact ⟨True.intro,fun hs => hold _ _ hs _ hz⟩
  simp only [challenger,if_neg pub,if_neg ext]
  cases eq : IBE.parsePrivate q.2 with
  | none => exact ⟨rfl,fun hs => hold _ _ hs _ hz⟩
  | some v =>
    rcases v with ⟨i,m,j,n⟩;dsimp only
    split
    · have target (x : Bool) (F : Components) :
        ((encrypt g p F u (if x then j else i) (if x then n else m) s.2).map fun r =>
          (encodeTuple [g.encTwist r.1.1,r.1.2],{s.1 with challenged:=true,targets:=[i,j]},r.2)) z=0 :=
        marked _ _ _ hz (fun _ => ⟨i,j,rfl⟩)
      exact ⟨(target b C).trans (target c D).symm,fun _ => target b C⟩
    · exact ⟨rfl,fun hs => hold _ _ hs _ hz⟩

theorem adaptive (g : P) (p : IBE.Params) (C D : Components) (b c : Bool) (u a) (A : Machine 3)
    (input : Word) (s : St) (z : Trace) (hz : ¬paired z.2.1) :
    A.runWith (challenger g p C b u a) input s z=A.runWith (challenger g p D c u a) input s z := by
  let left := challenger g p C b u a
  let right := challenger g p D c u a
  have run (X : ProbOracleComp (fun _ : Fin 3 × Word => Word) Word) (t : St) :
      ProbOracleComp.runWith left X t z=ProbOracleComp.runWith right X t z ∧
      (paired t.1 → ProbOracleComp.runWith left X t z=0) := by
    induction X using ProbOracleComp.induction generalizing t with
    | pure w => exact ⟨rfl,fun ht => hold _ _ ht _ hz⟩
    | sample_bind n k ih =>
      simp only [ProbOracleComp.runWith_sample_bind,PMF.bind_apply]
      exact ⟨tsum_congr fun i => congrArg _ (ih i t).1, fun ht => by simp [(fun i => (ih i t).2 ht)]⟩
    | query_bind q k ih =>
      simp only [ProbOracleComp.runWith_bind,ProbOracleComp.runWith_query,PMF.bind_apply]
      constructor
      · apply tsum_congr;intro r
        by_cases hr : paired r.2.1
        · rw [←(ih r.1 r.2).1,(ih r.1 r.2).2 hr,mul_zero,mul_zero]
        · rw [(localLaw g p C D b c u a q t r hr).1,(ih r.1 r.2).1]
      · intro ht;apply ENNReal.tsum_eq_zero.mpr;intro r
        by_cases hr : paired r.2.1
        · rw [(ih r.1 r.2).2 hr,mul_zero]
        · rw [(localLaw g p C D b c u a q t r hr).2 ht,zero_mul]
  exact (run (A.machine.runOracle A.time input) s).1

theorem native (g : P) (p : IBE.Params) (C D : Components) (b c : Bool) (A : Machine 3)
    (z : Trace) (hz : ¬paired z.2.1) :
    privacyExp g p C b A z=privacyExp g p D c A z := by
  simp only [privacyExp,PMF.bind_apply]
  exact tsum_congr fun k => congrArg _ (adaptive g p C D b c k.1 k.2 A _ _ z hz)

end Foundations.BonehFranklin.NoChallenge
