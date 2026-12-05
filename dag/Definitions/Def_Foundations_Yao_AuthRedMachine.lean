import Definitions.Def_Foundations_Yao_AuthRedInstall
import Definitions.Def_Foundations_Yao_AuthRedLast

/-! The single-oracle reduction with all four local handlers instantiated. -/
namespace Foundations.Yao.AuthRedMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling
abbrev W := List Bool
noncomputable def localM (p : Params) (k κ ι j T : ℕ) (M : Machine) (o : Fin 4) :=
  if o = 0 then AuthRedOrdinary.machine p k κ ι j T M else
    if o = 3 then AuthRedLast.machine p k κ ι j T M else
      AuthRedChannels.publicM (if o = 1 then paramsWord p else []) (T+AuthRedChannel.bound p κ)
def width (κ n : ℕ) (o : Fin 4) := if o = 0 then κ+1 else if o = 3 then n+1 else 0
def points (p : Params) (ι : ℕ) (o : Fin 4) :=
  if o = 0 then HostBatch.points ι p.gates else if o = 3 then [zStar p ι] else []

theorem widths (p : Params) (ι : ℕ) (i : Fin 4) (z : W) (hz : z ∈ points p ι i) : z.length = ι+3 := by
  unfold points at hz
  split at hz
  · exact HostBatch.point_width ι p.gates z hz
  · split at hz
    · rcases List.mem_singleton.mp hz with rfl;exact length_pt ..
    · contradiction

noncomputable def machine (p : Params) (k κ ι j : ℕ) (M : Machine) (A : Machine 1) :=
  AuthRedInstall.machine p κ A (localM p k κ ι j (AuthRedDriver.machine p κ A).time M) (width κ M.time) (points p ι)

theorem law {p : Params} {k κ ι : ℕ} {G : Impl PRF.sig} {F : W → W → W}
    (hc : PRFComputes (prfParams k κ ι) G F) (A : Machine 1) (j : Fin (nW p)) :
    AuthReductionLaw p ι κ F k A (machine p k κ ι j (G.machine PRF.Alg.eval) A) j := by
  apply AuthRedInstall.law _ _ _ _ _ _ _ _ _ _ (widths p ι)
  intro h o q s hq hs
  by_cases h0 : o=0
  · subst o;exact AuthRedOrdinary.law hc j _ h q s hq hs
  by_cases h3 : o=3
  · subst o;exact AuthRedLast.law hc j _ h q s hq hs
  have hb := AuthRedChannel.length_encode p κ s hs
  let T := (AuthRedDriver.machine p κ A).time
  have H := AuthRedChannels.run_public (if o=1 then paramsWord p else []) q (AuthRedChannel.encode p κ s)
    (T+AuthRedChannel.bound p κ) (by change q.length ≤ T at hq;omega) (by omega)
  by_cases h1 : o=1 <;> simp_all [localM,width,points,HostBatch.reply,Prog.encodeTuple_nil,
    AuthRedInline.localO,AuthRedDriver.oracle,T]

end Foundations.Yao.AuthRedMachine
