import Definitions.Def_Foundations_ECBCMixedWire

/-! Bounded terminal parser for variable-length strong forgery. -/
namespace Foundations.ECBCMixedRouter
open SigabaNeo Cslib Turing TRelay
open PRFMAC.TapeRed (CS parse_sound parse_complete repr encodeTuple_two)

def complete (n w : ℕ) : CS n w → Bool
  | some (p,_,_,_) => decide (p.val=2)
  | none => false

def router (n w : ℕ) : Router := {PRFMAC.TapeRed.router n w with acc := complete n w}

theorem routes (n L : ℕ) (v : List Bool) (i : Fin 4) :
    (router n L).route v i=(PRFMAC.TapeRed.router n L).route v i := by
  suffices aux : ∀ s : CS n L, (router n L).routeFrom s v i=(PRFMAC.TapeRed.router n L).routeFrom s v i from aux _
  induction v with
  | nil => intro s;rfl
  | cons b xs ih =>
    intro s
    simp only [Router.routeFrom]
    exact congrArg (fun v => (if PRFMAC.TapeRed.cDest n L s b=i then [b] else []) ++ v) (ih (PRFMAC.TapeRed.cStep n L s b))

theorem sound (n L : ℕ) (w : List Bool) (h : (router n L).acc ((router n L).ouRun w) = true) :
    ∃ m t, w = encodeTuple [m, t] ∧ m.length ≤ n ∧ t.length ≤ L ∧ (router n L).xw w = m ∧
      (router n L).vw w = t := by
  let R := PRFMAC.TapeRed.router n L
  change complete n L (R.ouRun w)=true at h
  rcases hw : R.ouRun w with _ | ⟨p, i, j, f⟩
  · rw [hw] at h;cases h
  rw [hw] at h
  have phase : p.val=2 := of_decide_eq_true h
  obtain ⟨hz,hi,hj,hrep,-,h2⟩ := parse_sound n L w p i j f hw
  have hf := h2 phase
  refine ⟨R.route w 2,R.route w 3,?_,by rw [hi];omega,by rw [hj];omega,?_,routes ..⟩
  · exact hrep.trans (by simp [PRFMAC.TapeRed.repr,phase,encodeTuple_two,R])
  · simp [Router.xw,routes,hz,R]

theorem accepts (n L : ℕ) (m t : List Bool) (hm : m.length≤n) (ht : t.length≤L) :
    (router n L).acc ((router n L).ouRun (encodeTuple [m,t]))=true := by
  change complete n L ((PRFMAC.TapeRed.router n L).ouRun _)=true
  rw [parse_complete n L m t hm ht]
  rfl

theorem bounded (n w : ℕ) : (router n w).Bounded := by
  intro o ho
  obtain ⟨m,t,-,hm,ht,hx,hv⟩ := sound n w o ho
  exact ⟨hx ▸ hm,hv ▸ ht⟩

noncomputable def checker (p : MAC.Params) (T w : ℕ) (A : Machine 1) :=
  trelay (router T w) A (MAC.paramsWord p)

theorem cost (p : MAC.Params) (T w : ℕ) (A : Machine 1) :
    (checker p T w A).cost ≤ tFactor (router T w) (MAC.paramsWord p).length*A.cost :=
  cost_trelay_le .. 
end Foundations.ECBCMixedRouter
