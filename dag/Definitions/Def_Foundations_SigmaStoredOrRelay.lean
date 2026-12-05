import Definitions.Def_Foundations_SigmaStoredOrPorts
namespace Foundations.SigmaStoredOrRelay
open SigabaNeo Cslib SigmaStoredOrPorts
open SigmaStoredOrCapture (Wd)
noncomputable def joint {U : Type} (O : Fin 3 × Wd → StateT U PMF Wd) (L : ℕ) (base : Wd)
    (q : Fin 3 × Wd) (s : Wd × U) :=
  (O (q.1,request q.1 q.2 base s.1) s.2).map (fun z =>
    let r := z.1.take L
    (r,store q.1 q.2 s.1 r,z.2))
theorem run {U : Type} (A : Machine 3) (L : ℕ) (base x : Wd) (O : Fin 3 × Wd → StateT U PMF Wd) (u : U) :
    (machine A L base).runWith O x u=(A.runWith (joint O L base) x ([],u)).map fun z => (z.1,z.2.2) := by
  let enc := fun t : Wd => encodeTuple [base,t]
  let inv := fun t : Wd => t.length≤A.time
  let port := ports A.time L base.length
  have h := IDWholeRelay.run port A L O enc inv (fun ch q t => some (request ch q base t)) (joint O L base)
    (by intro s hs;change (encodeTuple [base,s]).length≤space A.time base.length
        simp [GGMRoutine.len_pair,space];change s.length≤A.time at hs;omega)
    (fun ch q t hq ht => pre A.time L ch q base t hq ht)
  apply h
  · intro ch q t u hq ht
    simp only [port,ports,IDSessionHandler.serve,joint,PMF.map_comp,id_eq]
    conv_rhs => rw [←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro a _
    simp only [enc,result A.time L ch q base t _ hq ht (List.length_take_le ..),PMF.pure_map,
      (IDReturnFrames.pair _ _).1,(IDReturnFrames.pair _ _).2,Function.comp_apply]
  · intro ch q t u hq ht a ha
    obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    exact ⟨by change (store ch q t (z.1.take L)).length≤A.time; unfold store; split <;> assumption,List.length_take_le ..⟩
  · exact Nat.zero_le _
end Foundations.SigmaStoredOrRelay
