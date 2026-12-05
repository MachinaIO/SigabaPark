import Definitions.Def_Foundations_Yao_OneShotSeed

/-! The residual machine's calling convention. It receives the query, a bit
followed by the prefetched table and an explicitly sampled word of fair coins. -/

namespace Foundations.Yao.HandlerSeed
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling Cslib GlueP GGMHM

def pack (v : List Bool × Bool) := encodeTuple [v.1,[v.2]]

def L (κ g : ℕ) := 1+(8*g)*(2*(κ+1)+1)

theorem bound (ι g κ : ℕ) (h : List Bool → List Bool) (s : Bool) :
    (s :: HostBatch.reply h (κ+1) (HostBatch.points ι g)).length ≤ L κ g := by
  unfold HostBatch.reply
  have hh := Glue.length_encodeTuple_le ((HostBatch.points ι g).map fun z => (h z).take (κ+1)) (κ+1)
    (by intro w hw; obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw; exact List.length_take_le ..)
  simp only [List.length_map,HostBatch.points_length] at hh
  simp only [List.length_cons,L]; omega

def N (κ g T : ℕ) := 2*T+2*L κ g+2

noncomputable def sample (p : Params) (κ T : ℕ) :=
  let B := N κ p.gates T
  let n := OneShotSeed.count p κ
  parseCM [1,2] n (frmL 41 (max B n) [1,2,38]) (B+1) B

theorem run_sample (p : Params) (κ T : ℕ) (q es : List Bool) (hq : q.length ≤ T)
    (he : es.length ≤ L κ p.gates) :
    (sample p κ T).run (encodeTuple [q,es]) =
      (uniformWord (OneShotSeed.count p κ)).map fun seed => encodeTuple [q,es,seed] := by
  have hB : (encodeTuple [q,es]).length ≤ N κ p.gates T := by rw [PRFMAC.length_two]; unfold N; omega
  unfold sample
  rw [run_parseCM _ (by unfold Reserved; decide) _ _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by intro w hw; simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
        rcases hw with rfl|rfl <;> unfold N <;> omega) hB]
  apply Probability.PMF.map_congr_on_support
  intro c hc
  have hcL := BitString.mem_support_uniformList_iff.mp hc
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> simp [ld,updApp,N] <;> omega)]
  simp [ld,updApp]

def Cached (ι g κ : ℕ) (bank : List Bool) : Prop :=
  ∃ h : List Bool → List Bool, bank = HostBatch.reply h (κ+1) (HostBatch.points ι g)

def KernelRuns (K : Machine) (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (b : Bool) (T : ℕ) : Prop :=
  ∀ q (s : Bool) bank seed, q.length ≤ T → bank.length + 1 ≤ L κ p.gates →
    Cached ι p.gates κ bank → seed.length = OneShotSeed.count p κ →
    K.run (encodeTuple [q,s :: bank,seed]) = PMF.pure (pack (OneShotSeed.result p ι κ F j b s q bank seed))

noncomputable def localM (p : Params) (κ T : ℕ) (K : Machine) := (sample p κ T).andThenLin K

theorem law {p : Params} {ι κ T j : ℕ} {F : List Bool → List Bool → List Bool}
    {b : Bool} {K : Machine} (hk : KernelRuns K p ι κ F j b T)
    (q : List Bool) (s : Bool) (h : List Bool → List Bool) (hq : q.length ≤ T) :
    let bank := HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)
    (localM p κ T K).run (encodeTuple [q,s :: bank]) =
      (oneShot p (fun f x => stepAns p ι κ F f (val f x) j h) b (0,q) s).map pack := by
  dsimp only
  let bank := HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)
  have hb := bound ι p.gates κ h s
  rw [localM,Machine.run_andThenLin,run_sample p κ T q _ hq hb,PMF.bind_map,
    ← OneShotSeed.result_law,PMF.map_comp,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro seed hs
  exact hk q s bank seed hq hb ⟨h,rfl⟩ (BitString.mem_support_uniformList_iff.mp hs)

theorem cost_sample (p : Params) (κ T : ℕ) :
    let B := N κ p.gates T
    let n := OneShotSeed.count p κ
    (sample p κ T).cost ≤ KM*(B+2*(8*(B+1)+2)+3*n+(3*(5*max B n+2)+1)+3)^2 := by
  simpa only [sample,pcount_frmL,List.length_cons,List.length_nil] using
    cost_parseCM_le [1,2] (OneShotSeed.count p κ) (lf_frmL 41 (max (N κ p.gates T) (OneShotSeed.count p κ))
      [1,2,38]) (N κ p.gates T+1) (N κ p.gates T)

end Foundations.Yao.HandlerSeed
