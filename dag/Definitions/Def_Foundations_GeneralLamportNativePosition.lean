import Definitions.Def_Foundations_GeneralLamportNativeExtract
import Definitions.Def_Foundations_GeneralLamportNativeGame

/-! The ideal-table one-time game for an arbitrary native attacker. Before
the first signing query that uses the planted coordinate, a programmer can
answer without its preimage. The union bound counts only accepting runs
whose forgery supplies a preimage at such a fresh coordinate. -/
namespace Foundations.GeneralLamport.Native.Position
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open scoped ENNReal
abbrev Idx (a : Config) := Fin a.ids.length

noncomputable def withAnswer (a : Config) (ans : W → W) :
    Fin 1 × W → StateT Log PMF W := fun q log =>
  if Signature.IsMsg a.q q.2 ∧ (some 1 : Option ℕ).all (fun n => decide (log.length<n)) = true then
    PMF.pure (ans q.2,log++[(q.2,ans q.2)])
  else PMF.pure ([],log)

def answer (a : Config) (xs : Idx a → W) (m : W) := encodeTuple (select (mask (a.P m)) (List.ofFn xs))
def withheld (a : Config) (xs : Idx a → W) (j : Idx a) (m : W) :=
  if j∈a.P m then [] else answer a xs m

def bad (a : Config) (j : Idx a) (s : Log) := ∃ e∈s,j∈a.P e.1
def inv (a : Config) (s : Log) := s.length≤1 ∧ ∀ e∈s,Signature.IsMsg a.q e.1

noncomputable def play (a : Config) (A : Machine 1) (ys : Idx a → W) (ans : W → W) :=
  A.runWith (withAnswer a ans) (encodeTuple [Signature.paramsWord a.q,encodeTuple (List.ofFn ys)]) []

noncomputable def post (a : Config) (j : Idx a) (out : W) : W :=
  match decodeArgs 2 out with
  | some [m,σ] => extractWord (a.P m) j σ
  | _ => []

def hit (a : Config) (ys : Idx a → W) (j : Idx a) (r : W × Log) :=
  ¬bad a j r.2 ∧ (post a j r.1).length=a.p.outLen ∧ a.f (post a j r.1)=ys j

theorem inv_step (a : Config) (ans : W → W) (q : Fin 1 × W) (s : Log) (hs : inv a s)
    (b : W) (s' : Log) (hr : (b,s')∈(withAnswer a ans q s).support) : inv a s' := by
  unfold withAnswer at hr
  split_ifs at hr with h
  · simp only [PMF.support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hr
    obtain ⟨_,rfl⟩ := hr
    have hz : s.length=0 := by simpa using h.2
    obtain rfl := List.length_eq_zero_iff.mp hz
    exact ⟨by simp,by simpa using h.1⟩
  · simp only [PMF.support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hr
    exact hr.2 ▸ hs

theorem score_hit (a : Config) (ys : Idx a → W) (r : W × Log) (hi : inv a r.2)
    (hs : score a (List.ofFn ys) r=true) : ∃ j,hit a ys j r := by
  classical
  unfold score at hs
  split at hs
  · rename_i m σ hd
    obtain ⟨hm,ha,hfresh⟩ := of_decide_eq_true hs
    let query := r.2.head?.map Prod.fst
    have hq : ∀ q∈query,Signature.IsMsg a.q q := by
      intro q h;obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp h
      exact hi.2 e (List.mem_of_mem_head? he)
    have hne : query≠some m := by
      intro h
      obtain ⟨e,he,hm'⟩ := Option.map_eq_some_iff.mp h
      exact hfresh (List.mem_map.mpr ⟨e,List.mem_of_mem_head? he,hm'⟩)
    obtain ⟨j,hj,havoid,hw,he⟩ := fresh_extract a query m σ ys hm hq hne ha
    refine ⟨j,?_,by simpa [post,hd] using hw,by simpa [post,hd] using he⟩
    rintro ⟨e,hem,huses⟩
    have hh : r.2.head?=some e := by
      have hn := hi.1
      cases hr : r.2 with
      | nil => simp [hr] at hem
      | cons e' rest =>
        have : rest=[] := by rw [hr] at hn;simp at hn;assumption
        subst rest
        simp [hr] at hem
        simp [hem]
    exact havoid (by simpa [query,hh,GeneralLamport.revealed] using huses)
  · simp at hs

theorem identical (a : Config) (xs : Idx a → W) (j : Idx a) :
    ProbOracleComp.IdenticalUntilBad (spec := fun _ : Fin 1 × W => W)
      (withAnswer a (answer a xs)) (withAnswer a (withheld a xs j)) (bad a j) := by
  apply OracleComp.IdenticalUntilBad.probOracleComp
  refine ⟨?_,?_,?_⟩
  · intro q s _ b s' hgood
    show withAnswer a (answer a xs) q s (b,s')=withAnswer a (withheld a xs j) q s (b,s')
    unfold withAnswer
    split_ifs with hc
    · by_cases h : j∈a.P q.2
      · unfold withheld;rw [if_pos h,PMF.pure_apply,PMF.pure_apply]
        have ne (z : W) : (b,s')≠(z,s++[(q.2,z)]) := by
          intro he;apply hgood;exact ⟨(q.2,z),by simp [(Prod.mk.inj he).2],h⟩
        rw [if_neg (ne _),if_neg (ne _)]
      · simp [withheld,h]
    · rfl
  all_goals
    intro q s hs x hx
    change x∈(withAnswer a _ q s).support at hx
    unfold withAnswer at hx
    obtain ⟨e,he,hn⟩ := hs
    split_ifs at hx <;> simp only [PMF.support_pure,Set.mem_singleton_iff] at hx <;> subst x <;>
      exact ⟨e,by simp [he],hn⟩

theorem unseen (a : Config) (xs : Idx a → W) (j : Idx a) (x : W) :
    withheld a (Function.update xs j x) j=withheld a xs j := by
  funext m
  by_cases h : j∈a.P m
  · simp [withheld,h]
  · simp only [withheld,h,ite_false,answer,select_ordered]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hmem : i∈a.P m := by simpa [ordered] using hi
    have hne : i≠j := by intro eq;subst i;exact h hmem
    exact Function.update_of_ne hne ..

theorem position_bound (a : Config) (A : Machine 1) (xs : Idx a → W) :
    let ys := a.f ∘ xs
    (tableGame a A (List.ofFn xs)) true ≤ ∑ j : Idx a,
      (play a A ys (withheld a xs j)).toOuterMeasure
        {r | (post a j r.1).length=a.p.outLen ∧ a.f (post a j r.1)=ys j} := by
  classical
  let ys := a.f ∘ xs
  let real := play a A ys (answer a xs)
  have hmap : (List.ofFn xs).map a.f=List.ofFn ys := by simp [ys,List.map_ofFn]
  have eq : tableGame a A (List.ofFn xs)=real.map (score a (List.ofFn ys)) := by
    unfold tableGame;rw [hmap];rfl
  rw [eq,PMF.map_apply]
  simp only [PMF.toOuterMeasure_apply]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply tsum_le_tsum
  intro r
  by_cases hv : score a (List.ofFn ys) r=true
  · by_cases hr : r∈real.support
    · have hi := ProbOracleComp.runWith_invariant _ (inv a) (inv_step a _) _ [] ⟨by simp,by simp⟩ r.1 r.2 hr
      obtain ⟨j,hj⟩ := score_hit a ys r hi hv
      have hs : real r=(play a A ys (withheld a xs j)) r := (identical a xs j).run_apply _ _ r.1 r.2 hj.1
      simp only [hv,ite_true]
      apply le_trans _ (Finset.single_le_sum (f := fun j : Idx a =>
        Set.indicator {r : W × Log | (post a j r.1).length=a.p.outLen ∧ a.f (post a j r.1)=ys j}
          (play a A ys (withheld a xs j)) r) (fun _ _ => zero_le) (Finset.mem_univ j))
      exact hs.le.trans_eq (Set.indicator_of_mem (s := {v : W × Log | (post a j v.1).length=a.p.outLen ∧ a.f (post a j v.1)=ys j}) hj.2 _).symm
    · simp [hv,(PMF.apply_eq_zero_iff _ _).mpr hr]
  · simp [hv]

end Foundations.GeneralLamport.Native.Position
