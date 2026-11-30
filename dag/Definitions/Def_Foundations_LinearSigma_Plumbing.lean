import Definitions.Def_Foundations_LinearSigma_Arithmetic

/-! # Tape sampling, length checking, and calls with saved arguments -/
namespace Foundations.LinearSigma.Generic
open SigabaNeo SigabaNeo.Tape SigabaNeo.Lattices.Algo Cslib Turing
open SigabaNeo.Tape.Prog Foundations.CSM Foundations.DHM Foundations.SchnorrM
open TDFExchange (router cap routeK)

def coinShape (k : ℕ) : ShapeX k (.nop 3) (.nop 3) (.prim (.copy 1 2)) (3*k+2) 1 where
  lf_setup := trivial
  cf_setup := rfl
  wf_setup := trivial
  ng_core := rfl
  wf_core := trivial
  tbC_core := by decide
  tbD_core := by decide
  lf_post := trivial
  cf_post := rfl
  wf_post := trivial
  pc_pre := by simp [Prog.nop,pcount]
  pc_post := le_rfl

noncomputable def bits (k : ℕ) := machB k (.nop 3) (.nop 3) (.prim (.copy 1 2)) 0
theorem bits_run (k : ℕ) (w : Word) : (bits k).run w = BitString.uniformList k := by
  rw [bits,run_machBX (coinShape k)]
  simp only [run_nop,run_prim,Prim.apply,Function.update_self]
  exact PMF.map_id _

theorem bits_cost (k : ℕ) : (bits k).cost ≤ routeK*(k+1)^4 := by
  have h := mach_cost_leX (coinShape k) (by decide) 0 (4000*(k+1)) (1300000*(k+1)) (by omega) (by omega)
  change (bits k).cost ≤ _ at h
  calc
    _ ≤ _ := h
    _ = 40018*4000^4*(k+1)^4+1038*3^42*1300000^2*(k+1)^2 := by ring
    _ ≤ 40018*4000^4*(k+1)^4+1038*3^42*1300000^2*(k+1)^4 := by gcongr <;> first | omega | decide
    _ = _ := by rw [routeK,Nat.add_mul]

theorem det_router {b : ℕ} (r : Route (cap b)) : (router r).Deterministic :=
  deterministic_machBX r.shape _

def limit (B : ℕ) := 12*(B+1)
def bad (B : ℕ) : Word := List.replicate (B+1) false
def dummy (B : ℕ) := encodeTuple [[],[],bad B,[],[]]
def guardP (B : ℕ) : Prog 42 :=
  .prim (.copy 3 0) ⨾ NumberKit.dropN 3 (limit B) ⨾
    .ifBlank 3 (.prim (.copy 1 0)) (NumberKit.emitW 1 (dummy B))

def guardRoute (B : ℕ) : Route (cap B) where
  prog := guardP B
  loops := ⟨trivial,lf_dropN _ _,trivial,lf_emitW _ _⟩
  coins := by
    have hd := NumberKit.coinFree_dropN (3 : Fin 42) (limit B)
    have he := NumberKit.coinFree_emitW (1 : Fin 42) (dummy B)
    simpa [guardP,Prog.CoinFree,Prog.coinFreeB] using And.intro hd he
  weight := 4
  count := by
    simp [guardP,pcount,DHM.pcount_dropN,pcount_emitW,dummy,bad,Prog.encodeTuple_cons,
      Prog.encodeTuple_nil,limit,cap]
    omega

theorem guard_run (B : ℕ) (x : Word) : (router (guardRoute B)).run x =
    PMF.pure (if x.length ≤ limit B then x else dummy B) := by
  rw [router,run_machBX_zero (guardRoute B).shape,run_nop,run_nop]
  simp only [guardRoute,guardP,run_seq,run_prim,Prim.apply,NumberKit.run_dropN,run_ifBlank]
  by_cases hx : x.length ≤ limit B
  · have ht : x.length ≤ cap B+1 := by unfold limit cap at *; omega
    simp [hx,inputStore,List.take_of_length_le ht,List.drop_eq_nil_iff.mpr hx,Prim.apply]
  · have hd : (x.take (cap B+1)).drop (limit B) ≠ [] := by
      rw [ne_eq,List.drop_eq_nil_iff,List.length_take]; unfold cap limit at *; omega
    simp [hx,inputStore,hd,NumberKit.run_emitW]

/-- The arithmetic call consumes exactly its argument frame. -/
noncomputable def stage (b : ℕ) (R : Move (cap b)) (op next : Machine) :=
  (router R.block).andThenLin ((Carry.onFirst op (cap b)).andThenLin next)

theorem stage_run (b : ℕ) (R : Move (cap b)) (op next : Machine) (x arg : Word)
    (saved : List Word) (μ : PMF Word) (f : Word → PMF Word)
    (hr : (router R.block).run x = PMF.pure (encodeTuple (arg::saved)))
    (ha : op.run arg = μ)
    (hl : (encodeTuple (arg::saved)).length ≤ cap b)
    (hn : ∀ v ∈ μ.support, next.run (encodeTuple (v::saved)) = f v) :
    (stage b R op next).run x = μ.bind f := by
  rw [stage,Machine.run_andThenLin,hr,PMF.pure_bind,Machine.run_andThenLin,
    Prog.encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by simpa only [Prog.encodeTuple_cons] using hl),ha,PMF.bind_map]
  apply Schnorr.bind_congr_on_support
  intro v hv
  simpa only [Function.comp_apply,Prog.encodeTuple_cons v] using hn v hv

theorem det_stage (b : ℕ) (R : Move (cap b)) (op next : Machine)
    (h : op.Deterministic) (hh : next.Deterministic) : (stage b R op next).Deterministic :=
  Carry.deterministic_andThenLin _ _ (det_router _) (Carry.deterministic_andThenLin _ _
    (Carry.deterministic_onFirst _ h _) hh)

def charge (b a : ℕ) := 500000*(routeK*(b+1)^4)*(500000*(Carry.onFirstFactor (cap b)*a))
theorem cost_stage (b a : ℕ) (R : Move (cap b)) (op next : Machine)
    (hw : R.block.weight ≤ 100) (ho : op.cost ≤ a) :
    (stage b R op next).cost ≤ charge b a * next.cost := by
  unfold stage charge
  calc
    _ ≤ 500000*(routeK*(b+1)^4)*(500000*(Carry.onFirstFactor (cap b)*a)*next.cost) := by
      apply (Machine.cost_andThenLin_le_mul _ _).trans
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (TDFExchange.cost_router _ hw))
      exact (Machine.cost_andThenLin_le_mul _ _).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ ho))))
    _ = _ := by ring

end Foundations.LinearSigma.Generic
