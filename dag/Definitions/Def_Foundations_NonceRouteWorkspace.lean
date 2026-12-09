import Definitions.Def_Foundations_CramerShoup_RedJointCost
import Definitions.Def_Foundations_NonceRoutePlan

/-! The exchange compiler only uses its width parameter for framing. Populate
its legacy parameter record with fixed machines and put the required capacity
in its ciphertext-length slot. -/
namespace Foundations.NonceRouteWorkspace
open SigabaNeo SigabaNeo.Tape CSM

noncomputable def blank {ι : Type} (sig : ι → AlgSig) : Impl sig where
  machine _ := GlueP.boundedM (.prim (.clear 41)) 0
  deterministic _ _ := GlueP.deterministic_boundedM (.prim (.clear 41)) rfl 0

noncomputable def carrier (w : ℕ) : CramerShoup.Comp where
  P := ⟨7,3,2,[]⟩
  p := ⟨0,∅⟩
  pH := ⟨0,0,∅,0⟩
  hH := blank _
  pK := ⟨0,{[]},{[]},by simp,by simp,0⟩
  h := blank _
  pC := ⟨0,0,∅⟩
  e := blank _
  ctLen := w

theorem width_eq (w : ℕ) : nn (carrier w) = nn (carrier 0)+4096*w := by
  simp only [nn,Nb,Sz,pwE,pwH,pwK,pwC,Th,Tk,Te,Td,carrier]
  ring

noncomputable def padded (M N : Machine) := HashSignS.padM (max M.tapes N.tapes)

theorem pad_left (M N : Machine) : M.tapes ≤ (padded M N).tapes := Nat.le_max_left .. 
theorem pad_right (M N : Machine) : N.tapes ≤ (padded M N).tapes := Nat.le_max_right ..

end Foundations.NonceRouteWorkspace
