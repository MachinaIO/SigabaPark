import Definitions.Def_Foundations_SigmaAdaptiveSplice
import Definitions.Def_Foundations_SigmaBookReplay

namespace Foundations.SigmaAdaptiveSuffix
open SigabaNeo Cslib SigmaAdaptiveSplice
theorem fresh (g : ℕ) (b : List Bool) (hb : b.length≤g) :
    (uniformWord g).map (fun c => (b++c).take g)=(uniformWord (g-b.length)).map (fun c => b++c) := by
  have eq : (fun c : List Bool => (b++c).take g)=(fun c => b++c.take (g-b.length)) := by
    funext c;rw [List.take_append,List.take_of_length_le hb]
  rw [eq]
  simpa only [show g-b.length+b.length=g by omega,uniformWord] using GGMHM.map_take_uniform (g-b.length) b.length (fun c => b++c)
theorem book (g n : ℕ) (b p : List Bool) (hb : b.length≤g) (hp : p.length≤n) :
    (machine g n).run (job g n b p)=
      SigmaBookReplay.refreshed ⟨b.length,p.length,g-b.length,n-p.length⟩ b p := by
  rw [execution g n b p hb hp]
  let F := fun c v : List Bool => encodeTuple [c,v]
  let V := (uniformWord n).map (fun v => (p++v).take n)
  let C := (uniformWord g).map (fun c => (b++c).take g)
  have eq : (uniformWord g).bind (fun c => (uniformWord n).map (tapes g n b p c))=
      C.bind (fun c => V.map (F c)) := by simp only [C,V,F,PMF.bind_map,PMF.map_comp,Function.comp_def];rfl
  rw [eq,show C=_ from fresh g b hb,show V=_ from fresh n p hp,PMF.bind_map]
  simp only [SigmaBookReplay.refreshed,PMF.map_comp,Function.comp_def,F]
end Foundations.SigmaAdaptiveSuffix
