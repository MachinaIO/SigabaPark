import Definitions.Def_Foundations_Yao_AuthRedDriver
import Definitions.Def_Foundations_Yao_AuthRedQuery
import Definitions.Def_Foundations_Yao_AuthRedTest

/-! Inlining the ordinary and terminal handlers of the clocked authenticity
driver yields the exact reduction law. Only the compact joint secret is carried
between the source's requests and the final test. -/
namespace Foundations.Yao.AuthRedInline
open SigabaNeo SigabaNeo.Inline Relay InlineFwd Garbling Cslib

abbrev W := List Bool
abbrev S (p : Params) (κ : ℕ) := Option (AuthRedSeed.Secret p κ)
noncomputable def sample (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W) :=
  AuthRedSeed.sampled p ι κ F j (HostBatch.reply h (κ+1) (HostBatch.points ι p.gates))

noncomputable def last (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W)
    (w : W) (s : S p κ) := bitW (AuthRedSeed.event p ι κ F j h) (w,s)

theorem last_len (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W)
    (w : W) (s : S p κ) : (last p ι κ F j h w s).length = 1 := by
  unfold last bitW
  split <;> rfl

theorem reply (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W) (q : Fin 1 × W)
    (s : S p κ) (r : W × S p κ) (hr : r ∈ (oneShotS p (sample p ι κ F j h) q s).support) :
    r.1.length ≤ stepReplyBound p κ := by
  cases s with
  | some s => simpa [oneShotS] using (show r.1.length ≤ _ from by
                have he : r = ([],some s) := by simpa [oneShotS] using hr
                simp [he])
  | none =>
    cases he : authQuery p q.2 with
    | none => have hh : r = ([],none) := by simpa [oneShotS,he] using hr
              simp [hh]
    | some fx =>
      obtain ⟨f,x⟩ := fx
      rw [oneShotS,he,PMF.mem_support_map_iff] at hr
      obtain ⟨z,hz,rfl⟩ := hr
      obtain ⟨seed,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      exact stepView_length_le p ι κ F f (authQuery_valid he).1 _ j _ _

noncomputable def localO (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W) :=
  AuthRedDriver.oracle (paramsWord p) (oneShotS p (sample p ι κ F j h)) (last p ι κ F j h)

noncomputable def joint (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W)
    (q : Fin 4 × W) (s : S p κ × Unit) :=
  (localO p ι κ F j h q s.1).map fun r => (r.1,r.2,s.2)

def cap (p : Params) (κ : ℕ) := AuthRedDriver.limit p κ+1

theorem bound (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W) (o : Fin 4)
    (q : W) (s : S p κ × Unit) (r : W × S p κ × Unit) (hr : r ∈ (joint p ι κ F j h (o,q) s).support) :
    r.1.length ≤ cap p κ := by
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  unfold localO AuthRedDriver.oracle at hz
  simp only at hz
  split at hz
  · exact (reply _ _ _ _ _ _ _ _ _ hz).trans (by unfold cap AuthRedDriver.limit;omega)
  · split at hz
    · rw [PMF.mem_support_pure_iff] at hz; simp [hz,cap,AuthRedDriver.limit]; omega
    · split at hz
      · rw [PMF.mem_support_pure_iff] at hz;simp [hz,last_len,cap]
      · rw [PMF.mem_support_pure_iff] at hz;simp [hz]

def Valid (p : Params) {κ : ℕ} (s : S p κ) :=
  ∀ z ∈ s, IsCircuit p z.1 ∧ IsInput p z.2.1

theorem preserves (p : Params) (ι κ : ℕ) (F : W → W → W) (j : ℕ) (h : W → W)
    (o : Fin 4) (q : W) (s : S p κ × Unit) (hs : Valid p s.1) (r : W × S p κ × Unit)
    (hr : r ∈ (joint p ι κ F j h (o,q) s).support) : Valid p r.2.1 := by
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  unfold localO AuthRedDriver.oracle at hz
  simp only at hz
  split at hz
  · rcases s with ⟨_ | old,u⟩
    · cases he : authQuery p q with
      | none => have hh : z = ([],none) := by simpa [oneShotS,he] using hz
                simp [hh,Valid]
      | some fx =>
        obtain ⟨f,x⟩ := fx
        rw [oneShotS,he,PMF.mem_support_map_iff] at hz
        obtain ⟨v,hv,rfl⟩ := hz
        obtain ⟨seed,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hv
        simpa [Valid,AuthRedSeed.answer] using authQuery_valid he
    · have hh : z = ([],some old) := by simpa [oneShotS] using hz
      simpa [hh] using hs
  · split at hz
    · rw [PMF.mem_support_pure_iff] at hz;simpa [hz] using hs
    · split at hz <;> rw [PMF.mem_support_pure_iff] at hz <;> simpa [hz] using hs

variable {m : ℕ}
noncomputable def machine (p : Params) (κ : ℕ) (A : Machine 1) (H : Fin 4 → FwdRoutine (m+3) 1)
    (init : W) (Q : ℕ) :=
  fwdMachine H (AuthRedDriver.machine p κ A) init Q (cap p κ)

theorem law (p : Params) (k κ ι : ℕ) (F : W → W → W) (A : Machine 1) (j : Fin (nW p))
    (H : Fin 4 → FwdRoutine (m+3) 1) (enc : S p κ → W) (Q : ℕ) (hQ : ∀ o, (H o).time ≤ Q)
    (hh : ∀ (h : W → W) o q s, q.length ≤ (AuthRedDriver.machine p κ A).time → Valid p s →
      FwdRuns (PRF.evalOracle (ι+3) (fun z => PMF.pure (h z))) (H o) (layout q [] (enc s))
        fun u => (joint p ι κ F j h (o,q) (s,u)).map fun r => (layout q r.1 (enc r.2.1),r.2.2)) :
    AuthReductionLaw p ι κ F k A (machine p κ A H (enc none) Q) j := by
  intro h
  let D := AuthRedDriver.machine p κ A
  let O := PRF.evalOracle (ι+3) (fun z => PMF.pure (h z))
  let x := PRF.paramsWord (prfParams k κ ι)
  have hj := Relay.runWith_stateMap (localO p ι κ F j h) (joint p ι κ F j h)
    (fun s => (s,())) (fun _ _ => rfl) (D.machine.runOracle D.time x) none
  change D.runWith (joint p ι κ F j h) x (none,()) = (D.runWith (localO p ι κ F j h) x none).map _ at hj
  rw [machine,runWith_fwdMachine H D _ Q (cap p κ) O enc (Valid p) (joint p ι κ F j h) hQ
    (fun o q s hq hs => hh h o q s hq hs) (fun o q s t _ hs r hr => ⟨preserves _ _ _ _ _ _ o q (s,t) hs r hr,bound _ _ _ _ _ _ o q (s,t) r hr⟩)
    none (by simp [Valid]) rfl x (),hj,AuthRedSeed.run_law]
  have hd := AuthRedDriver.run p κ A (oneShotS p (sample p ι κ F j h)) (last p ι κ F j h)
    (reply p ι κ F j h) (fun w s => (last_len p ι κ F j h w s).le) x none
  change D.runWith (localO p ι κ F j h) x none = _ at hd
  rw [hd,PMF.map_comp,PMF.map_comp,PMF.map_comp]
  rfl

theorem cost (p : Params) (κ : ℕ) (A : Machine 1) (H : Fin 4 → FwdRoutine (m+3) 1) (init : W)
    (Q : ℕ) : (machine p κ A H init Q).cost ≤
      (fwdFactor0 H Q (cap p κ) init.length * wsFactor init.length) *
      (30*(HashSignS.factK 2 3 PKE.HybridRelay.clockC*(A.time+AuthRedDriver.limit p κ+1)^20)*(111*A.cost)) :=
  (cost_fwdMachine_le ..).trans (Nat.mul_le_mul_left _ (AuthRedDriver.cost ..))

end Foundations.Yao.AuthRedInline
