import Definitions.Def_Foundations_HMAC_RedStep
import Definitions.Def_Foundations_NMAC_FreshSim

/-! A closed simulator of the adaptive NMAC key game. Its input is the two
concatenated chaining keys. The fixed virtual input is independent of them. -/
namespace Foundations.HMAC.RedSimulation
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM Foundations.HashSignU

noncomputable def firstM (L : ℕ) : Machine :=
  parseM [1,2] (.prim (.copy 41 1)) (L+1) L

theorem first_run (o k : List Bool) (L : ℕ) (h : (encodeTuple [o,k]).length ≤ L) :
    (firstM L).run (encodeTuple [o,k]) = PMF.pure o := by
  have h' := h
  rw [PRFMAC.length_two] at h'
  rw [firstM,run_parseM [1,2] (by unfold Reserved; decide) (.prim (.copy 41 1)) trivial rfl _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro a (rfl|rfl) <;> omega) h]
  rfl

theorem first_cost (L : ℕ) : (firstM L).cost ≤ KM*(L+2*(8*(L+1)+2)+3)^2 :=
  cost_parseM_le (Q := .prim (.copy 41 1)) [1,2] trivial _ _

def H (t e c : ℕ) := (GGMRoutine.KD+5703)*(t+e+c+1)^6
def lim (t e : ℕ) := 2*t+2*e+2

noncomputable def overhead (A : Machine 1) (pw : List Bool) (E n : ℕ) (M : Machine) :=
  let h := H A.time E M.cost
  let L := lim A.time E
  let fi := (10*h*((pw.length+2)*(pw.length+3))+(h+2*n+4+17)+4*E+21)*A.cost
  500000*fi*(500000*(LamportPostU.unpack L).cost*(firstM L).cost)

theorem simulate (s : Setting) (A : Machine 1) (pw : List Bool) (hf : List Bool → List Bool → List Bool)
    (M : Machine)
    (hM : ∀ q k : List Bool, q.length ≤ A.time+1 → k.length=RedStep.wordLen s →
      M.run (encodeTuple [q,k]) = PMF.pure (encodeTuple [RedInput.answer (inParams s) (RedStep.digest s hf k) q,k]))
    (hlen : ∀ q k : List Bool, k.length=RedStep.wordLen s →
      (RedInput.answer (inParams s) (RedStep.digest s hf k) q).length ≤ s.chainLen) :
    ∃ S : Machine, (∀ k : List Bool, k.length=RedStep.wordLen s → S.run k = keyGame s pw hf A k) ∧
      S.cost ≤ overhead A pw (RedStep.wordLen s) s.chainLen M := by
  let E := RedStep.wordLen s
  let h := H A.time E M.cost
  let L := lim A.time E
  let ans := fun k q => RedInput.answer (inParams s) (RedStep.digest s hf k) q
  let O := fun q (k : List Bool) => PMF.pure (ans k q,k)
  obtain ⟨m,R,hr,hd⟩ := GGMRoutine.routine_of_machine_main A.time E M id (fun k => k.length=E) O
    (fun _ hk => hk.le) (fun q k hq hk => by simpa [O,ans] using hM q k hq hk)
  let I := A.inlineOracleInit (fun _ : Fin 1 => R) pw E (h+0*1) s.chainLen
  let P := (LamportPostU.unpack L).andThenLin (firstM L)
  refine ⟨I.andThenLin P,?_,?_⟩
  · intro k hk
    let oracle := fun (q : Fin 1 × List Bool) (_ : Unit) => PMF.pure (ans k q.2,())
    have hh : HandlesP A (fun _ : Fin 1 => R) oracle (fun _ => k) (fun _ => True) h 0 s.chainLen := by
      constructor
      · intro o q st hq _
        have he := hr q k hk
        rw [List.take_of_length_le (hq.trans (Nat.le_succ _))] at he
        simpa [O,oracle,h,H,ans] using he
      · intro o q st _ _ y hy
        change y ∈ (PMF.pure (ans k q,())).support at hy
        rw [PMF.mem_support_pure_iff] at hy
        exact ⟨trivial, hy ▸ hlen q k hk⟩
    rw [Machine.run_andThenLin,Machine.run_inlineOracleInitP A _ pw oracle (fun _ => k)
      (fun _ => True) E h 0 s.chainLen hh (fun _ _ => hk.le) () trivial k rfl,PMF.bind_map,
      RedInput.keyGame_eq,← PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support
    intro z hz
    have ho := StreamCipher.length_output_le A oracle pw () z hz
    change _ ≤ A.time at ho
    change P.run _ = _
    unfold P
    rw [Machine.run_andThenLin,LamportPostU.unpack_run _ z.1 k (by rw [LamportR.length_pairOut]; dsimp [L,lim,E];omega),
      PMF.pure_bind,first_run _ _ _ (by rw [PRFMAC.length_two];dsimp [L,lim,E];omega)]
    rfl
  · have hI := A.cost_inlineOracleInitP_le (fun _ : Fin 1 => R) pw E h 0 s.chainLen
    have hs : Nat.size (pw.length+2) ≤ pw.length+2 := Nat.size_le.mpr Nat.lt_two_pow_self
    have hi : I.cost ≤ (10*h*((pw.length+2)*(pw.length+3))+(h+2*s.chainLen+4+17)+4*E+21)*A.cost := by
      apply hI.trans
      change initFactor _ (h+0*1) _ _ _ * A.cost ≤ _
      unfold initFactor fixFactor
      simp only [Nat.zero_mul,Nat.add_zero,Nat.mul_one]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hs))) _) _) _)
    exact (Machine.cost_andThenLin_le_mul ..).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi)
      (Machine.cost_andThenLin_le_mul ..))

end Foundations.HMAC.RedSimulation
