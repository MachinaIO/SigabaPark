import Definitions.Def_Foundations_ThresholdBLSSpan

/-! The unchanged secret coordinate in the span-program reduction.
The same random vector serves setup and every subsequent signing request. -/
namespace Foundations.ThresholdBLSEmbedding
open SigabaNeo Pairing ThresholdBLSLinear
open ThresholdSpanSharing (Form shear)
variable (P : Certified.Params)
variable {R I : Type} [AddCommGroup R] [Module (F P) R] [Fintype R]

def slope (M : I → Form (F P) R) (u : R) (i : I) := M i (1,u)
def offset (M : I → Form (F P) R) (r : R) (i : I) := M i (0,r)

theorem row (M : I → Form (F P) R) (u r : R) (i : I) (a : F P) :
    M i (a,r+a • u)=a*slope P M u i+offset P M r i := by
  have e : (a,r+a • u)=a • (1,u)+(0,r) := by ext <;> simp [add_comm]
  rw [e,map_add,map_smul];rfl

theorem hidden (M : I → Form (F P) R) (J : Finset I) (h : ¬ThresholdSpanSharing.accepts M J) :
    ∃ u : R,∀ j : J,slope P M u j=0 := ThresholdSpanSharing.invisible_direction M J h

theorem corrupt (M : I → Form (F P) R) (u r : R) (i : I) (a : F P) (hz : slope P M u i=0) :
    M i (a,r+a • u)=offset P M r i := by rw [row,hz,mul_zero,zero_add]

def response (M : I → Form (F P) R) (u r : R) (i : I) (hash signature : W) :=
  weighted P [(slope P M u i,signature),(offset P M r i,hash)]

theorem response_law (M : I → Form (F P) R) (u r : R) (i : I) (a h : F P) :
    response P M u r i (encode P h) (sign P a h)=sign P (M i (a,r+a • u)) h := by
  have e := weighted_law P [(slope P M u i,h*a),(offset P M r i,h)]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at e
  unfold response sign
  rw [e,row]
  congr 1;ring

theorem joint {Y : Type} (a : F P) (u : R) (run : R → PMF Y) :
    (Cslib.Probability.PMF.uniformOfFintype R).bind (fun r => run (r+a • u)) =
      (Cslib.Probability.PMF.uniformOfFintype R).bind run := by
  have eqn := Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.addRight (a • u))
  conv_rhs => rw [←eqn,PMF.bind_map]
  rfl

end Foundations.ThresholdBLSEmbedding
