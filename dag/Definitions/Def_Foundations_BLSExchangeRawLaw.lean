import Definitions.Def_Foundations_BLSExchangeRawStages
namespace Foundations.BLSExchangeRawLaw
open SigabaNeo Cslib Pairing BLSExchange BLSAggregateWire RSAHashStages RSAHashWires ShamirRoot BLSExchangeRawStages
variable (P : Certified.Params)
abbrev K := ZMod P.val.q
def packet (a b t r : K P) := encodeTuple [g2 P a,group P t,g2 P t,group P b,group P r,group P (r*t+b*a)]
theorem instance_law (a b d u : K P) :
    (stages P d u).M.run (group P a ++ g2 P a ++ group P b) = PMF.pure (packet P a b (a+d) (u-b)) := by
  let l₀ := initLayout P
  let s₀ := [g2 P a,group P a,group P b,[],[]]
  have g1len (x : K P) : (group P x).length=n P := CurvePoint.point_len .. 
  have g2len (x : K P) : (g2 P x).length=k P := BLSReference.g2_len .. 
  have h₀ : s₀.map List.length=l₀ := by simp [s₀,l₀,initLayout,g1len,g2len]
  have install : (init P).M.run (group P a++g2 P a++group P b)=PMF.pure (encodeTuple s₀) :=
    BLSChallengeInstall.installed P 0 ⟨a.val,ZMod.val_lt _⟩ ⟨b.val,ZMod.val_lt _⟩
  let s₁ := group P (d+1*a) :: s₀
  let l₁ := n P :: l₀
  have h₁ : s₁.map List.length=l₁ := by simp [s₁,l₁,h₀,g1len,g2len]
  have run₁ := first_run P s₀ l₀ 1 a d (.reg 1) (.literal (group P d)) h₀ (by simp [s₀,eval]) (by simp [s₀,eval])
  let s₂ := g2 P (a+d) :: s₁
  let l₂ := k P :: l₁
  have h₂ : s₂.map List.length=l₂ := by simp [s₂,l₂,h₁,g1len,g2len]
  have run₂ := second_run P s₁ l₁ d a (.reg 1) h₁ (by simp [s₁,s₀,eval])
  let s₃ := group P (u+(-1)*b) :: s₂
  let l₃ := n P :: l₂
  have h₃ : s₃.map List.length=l₃ := by simp [s₃,l₃,h₂,g1len,g2len]
  have run₃ := first_run P s₂ l₂ (-1) b u (.reg 4) (.literal (group P u)) h₂ (by simp [s₂,s₁,s₀,eval]) (by simp [s₂,s₁,s₀,eval])
  let s₄ := group P (d*u+u*a) :: s₃
  let l₄ := n P :: l₃
  have h₄ : s₄.map List.length=l₄ := by simp [s₄,l₄,h₃,g1len,g2len]
  have run₄ := first_run P s₃ l₃ u a (d*u) (.reg 4) (.literal (group P (d*u))) h₃ (by simp [s₃,s₂,s₁,s₀,eval]) (by simp [s₃,s₂,s₁,s₀,eval])
  let s₅ := group P ((d*u+u*a)+(-d)*b) :: s₄
  let l₅ := n P :: l₄
  have h₅ : s₅.map List.length=l₅ := by simp [s₅,l₅,h₄,g1len,g2len]
  have run₅ := first_run P s₄ l₄ (-d) b (d*u+u*a) (.reg 6) (.reg 0) h₄ (by simp [s₄,s₃,s₂,s₁,s₀,eval]) (by simp [s₄,s₃,s₂,s₁,s₀,eval])
  unfold stages
  rw [followed _ _ _ _ install,followed _ _ _ _ run₁,followed _ _ _ _ run₂,followed _ _ _ _ run₃,
    followed _ _ _ _ run₄,followed _ _ _ _ run₅,route_run _ _ s₅ h₅]
  simp [finish,eval_tuple,eval,s₅,s₄,s₃,s₂,s₁,s₀,packet,sub_eq_add_neg,add_comm d a]
  <;> congr 3 <;> ring
end Foundations.BLSExchangeRawLaw
