import Definitions.Def_Foundations_Yao_OneShotLocal
import Definitions.Def_Foundations_Yao_GarbleCoins

/-! A concrete polynomial-length seed for a hybrid answer. Distinct points
are assigned their first occurrence in the gate schedule, so repeated points
reuse the same ideal word. An explicit fair-coin tape machine samples the seed. -/

set_option maxHeartbeats 3000000
namespace Foundations.Yao.OneShotSeed
open SigabaNeo Garbling Cslib HybridCoins SigabaNeo.Tape GlueP GGMHM

theorem in_schedule {p : Params} {ι : ℕ} (y : ↥(HybridCoins.points p.gates ι)) :
    PRF.funWord y.val ∈ HostBatch.points ι p.gates := by
  obtain ⟨t,_,ht⟩ := Finset.mem_image.mp y.property
  rw [← ht]
  let z := pt ι t.1 t.2.1 t.2.2.1 t.2.2.2
  have hl : z.length = ι+3 := length_pt ..
  have hr : PRF.funWord (PRF.wordFun (ι+3) z) = z := hl ▸ PRF.funWord_wordFun z
  rw [hr]
  exact OneShotLocal.mem_points t.1.isLt ..

def slot {p : Params} {ι : ℕ} (y : ↥(HybridCoins.points p.gates ι)) : Fin (8*p.gates) :=
  ⟨(HostBatch.points ι p.gates).idxOf (PRF.funWord y.val),
    HostBatch.points_length ι p.gates ▸ List.idxOf_lt_length_iff.mpr (in_schedule y)⟩

theorem slot_injective (p : Params) (ι : ℕ) : Function.Injective (slot (p := p) (ι := ι)) := by
  intro a b h
  have he := (List.idxOf_inj (y := PRF.funWord b.val) (in_schedule a)).mp (congrArg Fin.val h)
  apply Subtype.ext
  simpa only [PRF.wordFun_funWord] using congrArg (PRF.wordFun (ι+3)) he

def slots (p : Params) (κ : ℕ) := (nW p*(8*p.gates))*(κ+1)
def count (p : Params) (κ : ℕ) := coinCount p κ + slots p κ

def address (p : Params) (ι κ : ℕ) : Key p ι × Fin (κ+1) ↪ Fin (slots p κ) :=
  ((Function.Embedding.prodMap (Function.Embedding.refl _) ⟨slot,slot_injective p ι⟩).prodMap
    (Function.Embedding.refl _)).trans
    ((finProdFinEquiv.toEmbedding.prodMap (Function.Embedding.refl _)).trans finProdFinEquiv.toEmbedding)

def readBank (p : Params) (ι κ : ℕ) (f : Fin (slots p κ) → Bool) : Bank p ι κ :=
  fun i b => f (address p ι κ (i,b))

theorem readBank_law (p : Params) (ι κ : ℕ) :
    (unif (Fin (slots p κ) → Bool)).map (readBank p ι κ) = unif (Bank p ι κ) := by
  let e := Equiv.curry (Key p ι) (Fin (κ+1)) Bool
  change (unif _).map (e ∘ fun (f : Fin (slots p κ) → Bool) i => f (address p ι κ i)) = _
  rw [← PMF.map_comp,Probability.PMF.uniformOfFintype_pi_map_comp_embedding,
    Probability.PMF.uniformOfFintype_map_equiv]

def decode (p : Params) (ι κ : ℕ) (seed : List Bool) : Rand p κ × Bank p ι κ :=
  let halves := (Fin.appendEquiv (coinCount p κ) (slots p κ)).symm (PRF.wordFun (count p κ) seed)
  (coinEquiv p κ halves.1,readBank p ι κ halves.2)

theorem decode_law (p : Params) (ι κ : ℕ) :
    (uniformWord (count p κ)).map (decode p ι κ) = unif (Rand p κ × Bank p ι κ) := by
  let e := (Fin.appendEquiv (coinCount p κ) (slots p κ) (α := Bool)).symm
  unfold uniformWord BitString.uniformList
  rw [PMF.map_comp]
  have he : (decode p ι κ ∘ (List.ofFn : (Fin (count p κ) → Bool) → List Bool)) =
      (fun a => (coinEquiv p κ a.1,readBank p ι κ a.2)) ∘ e := by
    funext f
    have hf : PRF.wordFun (count p κ) (List.ofFn f) = f := PRF.wordFun_funWord f
    simp only [decode,Function.comp_apply,hf]; rfl
  rw [he]
  unfold count
  rw [← PMF.map_comp,Probability.PMF.uniformOfFintype_map_equiv]
  change (unif _).map _ = unif _
  have prodId := unif_prod_map (id : Rand p κ × Bank p ι κ → _)
  rw [PMF.map_id] at prodId
  rw [prodId,unif_prod_map]
  have honest : (unif _).map (coinEquiv p κ) = unif (Rand p κ) :=
    Probability.PMF.uniformOfFintype_map_equiv _
  conv_rhs => rw [← honest,PMF.bind_map]
  congr 1
  funext a
  simp only [Function.comp_apply]
  rw [← readBank_law p ι κ,PMF.map_comp]
  rfl

/-- The sampler retains the incoming payload and emits the entire seed as a second field. -/
noncomputable def machine (p : Params) (κ T : ℕ) : Machine :=
  parseCM [1] (count p κ) (frmL 41 (max T (count p κ)) [1,38]) (T+1) (2*T+1)

theorem run_machine (p : Params) (κ T : ℕ) (q : List Bool) (hq : q.length ≤ T) :
    (machine p κ T).run (encodeTuple [q]) =
      (uniformWord (count p κ)).map fun seed => encodeTuple [q,seed] := by
  rw [machine,run_parseCM _ (by unfold Reserved; decide) _ _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (by intro w hw; obtain rfl := List.mem_singleton.mp hw; omega)
    (by simp [Glue.length_encodeTuple]; omega)]
  apply Probability.PMF.map_congr_on_support
  intro c hc
  have hcL : c.length = count p κ := BitString.mem_support_uniformList_iff.mp hc
  rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> simp [ld,updApp] <;> omega)]
  simp [ld,updApp]

theorem cost_machine (p : Params) (κ T : ℕ) : (machine p κ T).cost ≤
    KM*((2*T+1)+(8*(T+1)+2)+3*count p κ+(2*(5*max T (count p κ)+2)+1)+3)^2 := by
  simpa only [machine,pcount_frmL,List.length_cons,List.length_nil,Nat.one_mul,Nat.add_zero,Nat.zero_add] using
    cost_parseCM_le [1] (count p κ) (lf_frmL 41 (max T (count p κ)) [1,38]) (T+1) (2*T+1)

def result (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (b done : Bool) (q bank seed : List Bool) : List Bool × Bool :=
  if done then ([],done) else
    match OneShotParse.parse p b q with
    | none => ([],done)
    | some (f,x) =>
      let (ρ,B) := decode p ι κ seed
      (stepView p ι κ F f (val f x) j (OneShotLocal.read (HostBatch.points ι p.gates) bank)
        (ρ,extendRF B),true)

/-- All residual randomness of one one-shot invocation comes from the sampler.
The input can be malformed and the host can return words of any length. -/
theorem result_law (p : Params) (ι κ : ℕ) (F : List Bool → List Bool → List Bool)
    (j : ℕ) (b done : Bool) (q : List Bool) (h : List Bool → List Bool) :
    (uniformWord (count p κ)).map (result p ι κ F j b done q
      (HostBatch.reply h (κ+1) (HostBatch.points ι p.gates))) =
      oneShot p (fun f x => stepAns p ι κ F f (val f x) j h) b (0,q) done := by
  change PMF.map (fun seed => result p ι κ F j b done q _ seed) _ = _
  rw [OneShotParse.oneShot_eq]
  cases done with
  | true => exact PMF.map_const _ _
  | false =>
    cases hp : OneShotParse.parse p b q with
    | none => simp only [result,Bool.false_eq_true,ite_false,hp]
              exact PMF.map_const _ _
    | some fx =>
      obtain ⟨f,x⟩ := fx
      have hf := (OneShotParse.parse_valid hp).1.1
      simp only [result,Bool.false_eq_true,ite_false,hp]
      rw [← OneShotLocal.localAns_reply p ι κ F j h f hf]
      let s := fun (c : Rand p κ × Bank p ι κ) =>
        stepView p ι κ F f (val f x) j
          (OneShotLocal.read (HostBatch.points ι p.gates) (HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)))
          (c.1,extendRF c.2)
      change PMF.map ((fun c => (s c,true)) ∘ decode p ι κ) _ = _
      rw [← PMF.map_comp,decode_law,unif_prod_map]
      unfold OneShotLocal.localAns
      rw [PMF.map_bind]
      congr 1
      funext ρ
      rw [PMF.map_comp]
      rfl

end Foundations.Yao.OneShotSeed
