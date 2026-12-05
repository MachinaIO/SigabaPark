import Definitions.Def_Foundations_CramerShoup_RedSeedTrace

/-! # Generic submission and view fetch on a distributed initial state -/
namespace Foundations.CSM.DriverSeed
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode

theorem expand {S V Y : Type} (P : PMF Y) (I : PMF (Word × S)) (fetch : S → PMF (Word × S))
    (core : Word × S → PMF Y) (μ : PMF V) (repr : V → S) (view : V → Word) (n : ℕ)
    (hi : I = μ.map (fun p => (([] : Word),repr p)))
    (hv : ∀ p ∈ μ.support, fetch (repr p) = PMF.pure (view p,repr p))
    (hl : ∀ p ∈ μ.support, (view p).length ≤ n)
    (run : (∀ a ∈ I.support, ∀ z ∈ (fetch a.2).support, z.1.length ≤ n) →
      P = I.bind fun a => (fetch a.2).bind core) :
    P = μ.bind fun p => core (view p,repr p) := by
  have bounds (a) (ha : a ∈ I.support) (z) (hz : z ∈ (fetch a.2).support) : z.1.length ≤ n := by
    rw [hi,PMF.mem_support_map_iff] at ha; obtain ⟨p,hp,rfl⟩ := ha
    rw [hv p hp,PMF.mem_support_pure_iff] at hz; exact hz ▸ hl p hp
  rw [run bounds,hi,PMF.bind_map]
  apply Cslib.Probability.PMF.bind_congr_on_support; intro p hp
  simp only [Function.comp_apply,hv p hp,PMF.pure_bind]

theorem standard {S V : Type} (C : CramerShoup.Comp) (O : Fin 4 × Word → StateT S PMF Word)
    (A : Machine 2) (x : Word) (s : S) (μ : PMF V) (repr : V → S) (view : V → Word)
    (hi : O (3,x) s = μ.map (fun p => (([] : Word),repr p)))
    (hv : ∀ p ∈ μ.support, O (2,[]) (repr p) = PMF.pure (view p,repr p))
    (hl : ∀ p ∈ μ.support, (view p).length ≤ redViewLen C) :
    (redDriver C x.length A).runWith O x s = μ.bind fun p =>
      A.runWith (fun q => O (q.1.castSucc.castSucc,q.2)) (view p) (repr p) :=
  expand _ _ _ _ _ _ _ _ hi hv hl (run_redDriver C x.length A O x rfl s)

end Foundations.CSM.DriverSeed
