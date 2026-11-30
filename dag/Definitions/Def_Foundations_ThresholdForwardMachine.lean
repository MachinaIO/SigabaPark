import Definitions.Def_Foundations_ThresholdOracleDriver
import Definitions.Def_Foundations_SchnorrIDC_SimCost

/-! # Assembling the one- and two-channel threshold forwarding machines -/
namespace Foundations.ThresholdForwardMachine
open SigabaNeo Cslib Relay Inline InlineFwd
open ThresholdOracleDriver (driver)
abbrev Word := List Bool
variable {ops host m : ℕ}
abbrev Ports (ops host m : ℕ) := Fin (ops+2) → FwdRoutine (m+3) host

noncomputable def machine (H : Ports ops host m) (A : Machine ops) (pw : Word) (V N Q L : ℕ) : Machine host :=
  fwdMachine H (driver A pw V N) [] Q L

noncomputable def states (H : Ports ops host m) := 1+∑ o,(9+(Fintype.card (H o).State+1))
noncomputable def size (H : Ports ops host m) (A : Machine ops) (pw : Word) (V N Q L : ℕ) :=
  A.cost+pw.length+V+N+Q+L+states H+3^m+m+39

theorem cost (H : Ports ops host m) (A : Machine ops) (pw : Word) (V N Q L : ℕ)
    (hin : ops≤3) (hout : host≤2) :
    (machine H A pw V N Q L).cost≤(400*360*3^12*10000+1000000)*(size H A pw V N Q L)^10 := by
  let y := size H A pw V N Q L
  let Z := states H
  have hY : 1≤y := by unfold y size;generalize 3^m=u at *;omega
  have hZ : Z≤y := by unfold Z y size;generalize 3^m=u at *;omega
  have hin' : ops+2≤5 := by omega
  have hpow : 3^(2*(ops+2)+2+m)≤3^12*y := by
    rw [pow_add]
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) (by unfold y size;generalize 3^m=u at *;omega)
  have hst : ∀ o,(H₀ H o).states=Fintype.card (H o).State+1 := fun o => Fintype.card_option
  have zEq : (1+∑ o,(9+(H₀ H o).states))=Z := by simp only [Z,states,hst]
  have h1 : Z+4≤5*y := by omega
  have h2 : 4*(2*(ops+2)+2+m)+14+Nat.size Z≤100*y := by
    have := EtMR.size_le_self' Z
    unfold y size at *;generalize 3^m=u at *;omega
  have hD : linDescFactor (H₀ H)≤360*3^12*500*y^3 := by
    unfold linDescFactor
    rw [zEq]
    dsimp only
    calc
      _ ≤ 360*(3^12*y)*(5*y)*(100*y) := by gcongr
      _ = _ := by ring
  have ch : chanFactor host≤99 := by
    have h (v : ℕ) (h : v≤2) : chanFactor v≤99 := by interval_cases v <;> decide
    exact h host hout
  have wc : wsFactor 0=6 := by decide
  have cycle : Q+2*L+4*(ops+2)+22≤4*y := by unfold y size;generalize 3^m=u at *;omega
  have cub : y≤y^3 := Nat.le_self_pow (by decide) _
  have hfac : fwdFactor0 H Q L 0*wsFactor 0 ≤ ((99*(360*3^12*500+4)+1)*6)*y^3 := by
    unfold fwdFactor0 linFactor
    rw [wc]
    calc
      _ ≤ (99*(360*3^12*500*y^3+4*y^3)+y^3)*6 := by gcongr <;> omega
      _ = _ := by ring
  have hd := ThresholdOracleDriver.cost_uniform A pw V N
  have hd' : (driver A pw V N).cost ≤ 4*y^7 := hd.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold y size;generalize 3^m=u at *;omega) _))
  have sum := cost_fwdMachine_le H (driver A pw V N) [] Q L
  apply sum.trans
  apply (Nat.mul_le_mul hfac hd').trans
  unfold y
  ring_nf
  omega

theorem run {σ τ : Type} (H : Ports ops host m) (A : Machine ops) (pw : Word) (V N Q L : ℕ)
    (O : Fin host × Word → StateT τ PMF Word) (enc : σ → Word) (inv : σ → Prop)
    (init : Word → σ × τ → PMF (σ × τ)) (step : Fin ops × Word → StateT (σ × τ) PMF Word)
    (finish : Word → StateT (σ × τ) PMF Word)
    (small : ∀ q s, ∀ r ∈ (finish q s).support,r.1.length≤N)
    (budget : ∀ o,(H o).time≤Q)
    (realizes : ∀ o q s,q.length≤(driver A pw V N).time → inv s →
      FwdRuns O (H o) (layout q [] (enc s)) (fun u =>
        (ThresholdOracleDriver.oracle init step finish (o,q) (s,u)).map
          (fun r => (layout q r.1 (enc r.2.1),r.2.2))))
    (stable : ∀ o q s u,q.length≤(driver A pw V N).time → inv s →
      ∀ r ∈ (ThresholdOracleDriver.oracle init step finish (o,q) (s,u)).support,inv r.2.1 ∧ r.1.length≤L)
    (s : σ) (hs : inv s) (empty : enc s=[]) (x : Word) (hx : x.length≤V) (u : τ) :
    (machine H A pw V N Q L).runWith O x u =
      ((init x (s,u)).bind (fun z => (A.runWith step pw z).bind (fun r => finish r.1 r.2))).map
        (fun r => (r.1,r.2.2)) := by
  rw [machine,runWith_fwdMachine H _ _ _ _ O enc inv _ budget realizes stable s hs empty,
    ThresholdOracleDriver.law _ _ _ _ _ _ _ small _ hx]

end Foundations.ThresholdForwardMachine
