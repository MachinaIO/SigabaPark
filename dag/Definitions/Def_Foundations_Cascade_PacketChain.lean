import Definitions.Def_Foundations_Cascade_PacketBranch

/-! # Chaining clocked packet stages

Each downstream parser receives the previous stage's public output bound.
Consequently intermediate nesting and framing need no global padding.
-/
namespace Foundations.Cascade.PacketChain
open SigabaNeo Cslib ShamirRoot PacketRoute Yao.PrepWriter

def fits (a : Stage) (x y : Word) (h : y∈(a.M.run x).support) : y.length≤a.bound :=
  (ElGamalM.length_le_time_of_mem _ _ _ h).trans (a.M.time_le_cost.trans a.cost)

theorem pure_fits (a : Stage) (x y : Word) (h : a.M.run x=PMF.pure y) : y.length≤a.bound :=
  fits a x y (by simp [h])

noncomputable def chain (a : Stage) (b : ℕ → Stage) := ShamirRoot.seq a (b a.bound)

theorem pure_chain (a : Stage) (b : ℕ → Stage) (x y : Word) (h : a.M.run x=PMF.pure y)
    {d : PMF Word} (hb : y.length≤a.bound → (b a.bound).M.run y=d) :
    (chain a b).M.run x=d := (followed _ _ _ _ h).trans (hb (pure_fits _ _ _ h))

theorem map_chain {α : Type} (a : Stage) (b : ℕ → Stage) (x : Word)
    (d : PMF α) (enc : α → Word) (h : a.M.run x=d.map enc)
    (post : α → PMF Word) (hp : ∀ v∈d.support,(enc v).length≤a.bound →
      (b a.bound).M.run (enc v)=post v) : (chain a b).M.run x=d.bind post := by
  rw [chain,ShamirRoot.seq,Machine.run_andThenLin,h,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro v hv
  exact hp v hv (fits a x _ (by rw [h];exact (PMF.mem_support_map_iff ..).mpr ⟨v,hv,rfl⟩))

noncomputable def carry (a : Stage) (m : ℕ → Stage) (b : ℕ → Stage) :=
  chain a (fun n => chain (first n (m n)) b)

theorem carry_run {α : Type} (a : Stage) (m : ℕ → Stage) (b : ℕ → Stage)
    (x arg : Word) (tail : List Word) (h : a.M.run x=PMF.pure (encodeTuple (arg::tail)))
    (d : PMF α) (enc : α → Word) (hm : (encodeTuple (arg::tail)).length≤a.bound →
      ((m a.bound).M.run arg)=d.map enc)
    (post : α → PMF Word) (hb : ∀ v∈d.support,
      (encodeTuple (enc v::tail)).length≤(first a.bound (m a.bound)).bound →
      (b (first a.bound (m a.bound)).bound).M.run (encodeTuple (enc v::tail))=post v) :
    (carry a m b).M.run x=d.bind post := by
  apply pure_chain _ _ _ _ h
  intro ha
  apply map_chain _ _ _ d (fun v => encodeTuple (enc v::tail)) _ post hb
  rw [first_run _ _ _ _ ha,hm ha,PMF.map_comp]
  rfl

theorem pure_carry (a : Stage) (m : ℕ → Stage) (b : ℕ → Stage) (x arg y : Word) (tail : List Word)
    (h : a.M.run x=PMF.pure (encodeTuple (arg::tail)))
    (hm : (encodeTuple (arg::tail)).length≤a.bound → (m a.bound).M.run arg=PMF.pure y)
    {d : PMF Word} (hb : (encodeTuple (y::tail)).length≤(first a.bound (m a.bound)).bound →
      (b (first a.bound (m a.bound)).bound).M.run (encodeTuple (y::tail))=d) :
    (carry a m b).M.run x=d := by
  apply pure_chain _ _ _ _ h
  intro ha
  apply pure_chain _ _ _ (encodeTuple (y::tail)) _ hb
  rw [first_run _ _ _ _ ha,hm ha,PMF.pure_map]

end Foundations.Cascade.PacketChain
