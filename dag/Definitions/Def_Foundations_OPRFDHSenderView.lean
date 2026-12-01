import Definitions.Def_Foundations_OPRFDHTranscript
import CslibFrontier.Probability.PMF.Uniform

/-! # Sender privacy in the DH OPRFs (§11.6.3)
Work in exponent coordinates of a prime-order cyclic group. The sender kernel
can depend on its complete public-oracle tables, prior transcript and private
coins. Its result records the full sender view and its chosen response.
The result for OPRF2 includes the receiver's unblinded group element jointly
with the sender view, before the final public hash is applied. -/
namespace Foundations.OPRFDHSenderView
open OPRFDHTranscript Cslib.Probability.PMF
variable {F V : Type} [Field F] [DecidableEq F] [Fintype F] [Fintype Fˣ]

noncomputable def run (a k : F) (respond : F → PMF (V × F)) : PMF (V × F) :=
  (uniformOfFintype Fˣ).bind fun r => (uniformOfFintype F).bind fun t =>
    let v := blind a r t
    (respond v).map (fun z => (z.1,unblind k z.2 r t))

/-- The simulated sender sees a uniform challenge. Given a malicious reply, the
receiver's residual error is sampled uniformly over the nonzero field elements. -/
noncomputable def ideal (a k : F) (respond : F → PMF (V × F)) : PMF (V × F) :=
  (uniformOfFintype F).bind fun v => (respond v).bind fun z =>
    if z.2=v*k then PMF.pure (z.1,a*k)
    else (uniformOfFintype Fˣ).map fun e : Fˣ => (z.1,a*k+(e:F))

private theorem residual (a k v : F) (z : V × F) :
    (uniformOfFintype Fˣ).map (fun r : Fˣ => (z.1,a*k+(z.2-v*k)/(r:F))) =
      (if z.2=v*k then PMF.pure (z.1,a*k)
       else (uniformOfFintype Fˣ).map fun e : Fˣ => (z.1,a*k+(e:F))) := by
  split
  · rename_i h; simp only [h,sub_self,zero_div,add_zero]; exact PMF.map_const ..
  · rename_i h
    let e := Units.mk0 (z.2-v*k) (sub_ne_zero.mpr h)
    have eq := congrArg (fun μ : PMF Fˣ => μ.map (fun u : Fˣ => (z.1,a*k+(u:F)))) (wrong_error_uniform e)
    simpa [PMF.map_comp,Function.comp_def,e,div_eq_mul_inv] using eq

theorem joint (a k : F) (respond : F → PMF (V × F)) : run a k respond = ideal a k respond := by
  let cont := fun (r : Fˣ) (v : F) =>
    (respond v).map fun z => (z.1,a*k+(z.2-v*k)/(r:F))
  have rerand (r : Fˣ) : (uniformOfFintype F).bind (fun t =>
      (respond (blind a r t)).map fun z => (z.1,unblind k z.2 r t)) =
      (uniformOfFintype F).bind (cont r) := by
    apply uniformOfFintype_bind_bijective (f:=blind a r) (Equiv.addLeft (a*(r:F))).bijective
    intro t
    apply congrArg (fun f => (respond (blind a r t)).map f)
    funext z
    congr 1
    unfold unblind blind
    field_simp
    ring
  unfold run ideal
  rw [show (fun r : Fˣ => (uniformOfFintype F).bind (fun t =>
      (respond (blind a r t)).map fun z => (z.1,unblind k z.2 r t))) =
      (fun r => (uniformOfFintype F).bind (cont r)) from funext rerand,PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext v
  unfold cont
  simp only [PMF.map]
  rw [PMF.bind_comm]
  apply congrArg (PMF.bind _)
  funext z
  exact residual a k v z

theorem sender_view (a k : F) (respond : F → PMF (V × F)) :
    (run a k respond).map Prod.fst =
    (uniformOfFintype F).bind fun v => (respond v).map Prod.fst := by
  rw [joint,ideal,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext v
  rw [PMF.map_bind,PMF.map]
  apply congrArg (PMF.bind _)
  funext z
  split
  · exact PMF.pure_map .. 
  · rw [PMF.map_comp]; exact PMF.map_const ..

/-- OPRF1 with the public full-group oracle exposes whether its hash value is
the identity. A nonzero hash exponent always gives a nonidentity message. -/
theorem first_identity (a : F) (r : Fˣ) : blind a r 0 = 0 ↔ a=0 := by
  simp [blind,Units.ne_zero]

end Foundations.OPRFDHSenderView
