import Definitions.Def_Foundations_NextBitSuffix
import Definitions.Def_Foundations_ElGamal_Machines
import CslibFrontier.Crypto.Primitives.PRG.NextBit

/-! Machine realization and averaging of the next-bit hybrid in Theorem 3.6. -/
namespace Foundations.NextBitHybrid
open SigabaNeo Cslib Cslib.Crypto.PRG Cslib.Probability.PMF NextBitSuffix

abbrev Gen (p : Foundations.PRG.Params) := Generator (Fin p.seedLen → Bool) (Fin p.outLen → Bool)
def GenLaw (p : Foundations.PRG.Params) (im : Impl Foundations.PRG.sig) (G : Gen p) :=
  ∀ s, Foundations.PRG.gen p im (List.ofFn s) = PMF.pure (List.ofFn (G s))

theorem exists_gen (p : Foundations.PRG.Params) (im : Impl Foundations.PRG.sig)
    (hf : Foundations.PRG.WellFormed p im) : ∃ G, GenLaw p im G := by
  classical
  have h (s : Fin p.seedLen → Bool) : ∃ f : Fin p.outLen → Bool,
      Foundations.PRG.gen p im (List.ofFn s) = PMF.pure (List.ofFn f) := by
    obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det (im.machine Foundations.PRG.Alg.gen)
      (im.deterministic _ rfl) (encodeTuple [Foundations.PRG.paramsWord p,List.ofFn s])
    have hh : ∃ v, Foundations.PRG.gen p im (List.ofFn s) = PMF.pure v := by
      unfold Foundations.PRG.gen out1 Impl.run
      rw [hw,PMF.pure_map,PMF.pure_map]
      exact ⟨_,rfl⟩
    obtain ⟨v,hv⟩ := hh
    have len := hf (List.ofFn s) (by simp) v (by simp [hv])
    refine ⟨fun i => v[i.val]'(by omega),?_⟩
    rw [hv]
    congr 1
    apply List.ext_getElem <;> simp [len]
  choose g hg using h
  exact ⟨⟨g⟩,hg⟩

def suffix {m : ℕ} (i : Fin m) (r : Bool) (z : Fin m → Bool) :=
  r :: (List.ofFn z).drop (i.val+1)

def hybrid {m : ℕ} (i : Fin m) (r : Bool) (z y : Fin m → Bool) :=
  fun j : Fin m => if j.val < i.val then y j else if j=i then r else z j

theorem concat {m : ℕ} (i : Fin m) (r : Bool) (z y : Fin m → Bool) :
    (List.ofFn y).take i.val ++ suffix i r z = List.ofFn (hybrid i r z y) := by
  apply List.ext_getElem
  · simp [suffix,Nat.min_eq_left i.isLt.le]; omega
  · intro j hj hk
    have h : j < m := by simpa using hk
    by_cases lt : j < i.val
    · rw [List.getElem_append_left (by simp [lt,i.isLt.le])]
      simp [hybrid,lt]
    · rw [List.getElem_append_right (by simp [i.isLt.le]; omega)]
      by_cases eq : j = i.val
      · subst j; simp [suffix,hybrid,i.isLt.le]
      · have hj' : 0 < j-i.val := by omega
        obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
        simp [suffix,hybrid,lt,Fin.ext_iff,eq,i.isLt.le,hd,List.getElem_cons_succ,
          show i.val+1+d=j by omega]

noncomputable def bitTest (p : Foundations.PRG.Params) (A : Machine) (y : Fin p.outLen → Bool) :=
  (A.run (Foundations.PRG.challengeWord p (List.ofFn y))).map fun w => decide (w=[true])

noncomputable def win (p : Foundations.PRG.Params) (G : Gen p) (A : Machine)
    (i : Fin p.outLen) (r : Bool) (z : Fin p.outLen → Bool) :=
  G.outputDist.bind fun y => (bitTest p A (hybrid i r z y)).map fun b => decide (b=y i)

def factor (p : Foundations.PRG.Params) :=
  QFetchU.factor 0 p.outLen p.outLen * (500000*budget p)

theorem fixed (p : Foundations.PRG.Params) (im : Impl Foundations.PRG.sig) (G : Gen p)
    (hg : GenLaw p im G) (A : Machine) (i : Fin p.outLen) (r : Bool) (z : Fin p.outLen → Bool) :
    let P := machine p i (suffix i r z) A
    Foundations.PRG.predWinProb p im P = (win p G A i r z true).toReal ∧
      P.cost ≤ factor p*A.cost := by
  intro P
  have l : i.val+(suffix i r z).length=p.outLen := by simp [suffix]; omega
  constructor
  · have exp : Foundations.PRG.predExp p im P =
        G.outputDist.bind (fun y => (A.run (Foundations.PRG.challengeWord p
          (List.ofFn (hybrid i r z y)))).map fun w => (List.ofFn y,(w,some i.val))) := by
      unfold Foundations.PRG.predExp Generator.outputDist
      change (((uniformOfFintype (Fin p.seedLen → Bool)).map List.ofFn).bind _) = _
      rw [PMF.bind_map,PMF.bind_map]
      congr 1
      funext s
      simp only [Function.comp_apply,hg s,PMF.pure_bind]
      let y := G s
      have ho : Foundations.PRG.predOracle p (List.ofFn y) (Fin.last 0,unary i.val) none =
          PMF.pure ((List.ofFn y).take i.val,some i.val) := by simp [Foundations.PRG.predOracle,unary,i.isLt]
      change ((machine p i _ A).runWith (Foundations.PRG.predOracle p (List.ofFn y)) _ none).map _ = _
      rw [machine,QFetchU.machine_law _ _ _ _ _ (by rw [ho]; simp),ho,PMF.pure_bind,
        LamportR.runWith_closed,Machine.run_andThenLin,prep_law _ _ _ (by simp [i.isLt.le,l]),
        PMF.pure_bind,concat]
      simp only [PMF.map_comp]
      rfl
    unfold Foundations.PRG.predWinProb
    rw [exp]
    let M := G.outputDist.bind (fun y => (A.run (Foundations.PRG.challengeWord p
          (List.ofFn (hybrid i r z y)))).map fun w => (List.ofFn y,(w,some i.val)))
    classical
    have e : win p G A i r z = M.map (fun u => decide (Foundations.PRG.predWins u.1 u.2)) := by
      simp only [M,win,bitTest,PMF.map_bind,PMF.map_comp]
      congr 1
      funext y
      congr 1
      funext w
      apply Bool.decide_congr
      simp only [Foundations.PRG.predWins,Option.getD_some]
      rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
      cases y i <;> by_cases hw : w=[true] <;> simp [hw]
    rw [e]
    unfold prob
    rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    congr 2
    ext u
    simp
  · have hc := QFetchU.machine_cost (unary i.val) i.val ((prep p (suffix i r z)).andThenLin A)
    have hc₂ := Machine.cost_andThenLin_le_mul (prep p (suffix i r z)) A
    have hc₃ := prep_cost p (suffix i r z) (by omega)
    have hm : QFetchU.factor 0 i.val i.val ≤ QFetchU.factor 0 p.outLen p.outLen := by
      unfold QFetchU.factor; gcongr <;> exact i.isLt.le
    simp only [unary,List.length_replicate] at hc
    exact hc.trans (by unfold factor; rw [Nat.mul_assoc]; gcongr; exact hc₂.trans (by gcongr))
end Foundations.NextBitHybrid
