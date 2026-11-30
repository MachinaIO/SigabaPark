import Definitions.Def_Foundations_HybridROMChallenge
import Definitions.Def_Foundations_ROMHashImpl
import Definitions.Def_Foundations_PKE

/-! # Single-use encapsulation with adaptive plaintexts (Boneh–Shoup §11.4–11.5)

Key generation and challenge encapsulation coins can be drawn before the
adversary selects its message pair. The scheme's derivation machine evaluates
the shared oracle. The challenge channel releases the encapsulation only once.
The independently keyed game keeps the same bounded public random oracle. -/
namespace Foundations.HybridROMCPA
open SigabaNeo Cslib ROM HybridROMChallenge
structure Instance where
  pk : Word
  header : Word
  secret : Word

variable (h : ROM.Params) (p : PKE.Params)
abbrev DEM := Word → Word → PMF Word
noncomputable def calls (p : PKE.Params) (E : DEM) (header key : Word) (b : Bool) : Calls Bool 1 :=
  fun q used => if used then PMF.pure ([],true) else
    match decodeArgs 2 q.2 with
    | some [u,v] => if PKE.IsMsg p u ∧ PKE.IsMsg p v ∧ u.length=v.length then
        (E key (if b then v else u)).map fun c => (encodeTuple [header,c],true)
      else PMF.pure ([],false)
    | _ => PMF.pure ([],false)

noncomputable def play (E : DEM) (b : Bool) (A : Machine 2) (a : Instance) (key : Word) (s : ROM.State) :=
  A.runWith (handler (hash h true) (calls p E a.header key b)) (PKE.view p a.pk) (false,s)

noncomputable def experiment (μ : PMF Instance) (E : DEM) (b : Bool) (A : Machine 2) (real : Bool) :=
  μ.bind fun a => (if real then (ROMHashImpl.kdf h).out1 h 0 (ROMKDF.paramsWord h) [a.secret] empty
    else (uniformWord h.outLen).map (fun k => (k,empty))).bind fun r =>
      (play h p E b A a r.1 r.2).map Prod.fst

noncomputable def trial (μ : PMF Instance) := μ.bind fun a => (uniformWord h.outLen).map (a,·)
noncomputable def joint (μ : PMF Instance) (E : DEM) (b : Bool) (A : Machine 2) :=
  (trial h μ).bind fun r => (play h p E b A r.1 r.2 empty).map (r,·)
noncomputable def hit (μ : PMF Instance) (E : DEM) (b : Bool) (A : Machine 2) :=
  prob (joint h p μ E b A) fun r => r.1.1.secret ∈ r.2.2.2.publicLog

theorem point (μ : PMF Instance) (valid : ∀ a ∈ μ.support,a.secret.length ≤ h.maxInput)
    (E : DEM) (b : Bool) (A : Machine 2) :
    |(experiment h p μ E b A false [true]).toReal-(experiment h p μ E b A true [true]).toReal| ≤ hit h p μ E b A := by
  let run := fun (c : Bool) (r : Instance × Word) => (play h p E b A r.1 r.2
    (if c then program (record false empty r.1.secret) r.1.secret r.2 else empty)).map Prod.fst
  have eq (c : Bool) : experiment h p μ E b A c = (trial h μ).bind (run c) := by
    unfold experiment trial
    rw [PMF.bind_bind]
    apply Probability.PMF.bind_congr_on_support
    intro a ha
    cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,PMF.bind_map,Function.comp_def,run]
    rw [ROMHashImpl.kdf_law h a.secret (valid a ha),hash_fresh _ _ _ _ (valid a ha) rfl,PMF.bind_map]
    rfl
  rw [eq false,eq true]
  apply ROMMixture.average (trial h μ) (run false) (run true) [true]
    (fun r => play h p E b A r.1 r.2 empty) (fun r => {z | r.1.secret ∈ z.2.2.publicLog})
  intro r hr
  obtain ⟨a,ha,hr⟩ := (PMF.mem_support_bind_iff ..).mp hr
  obtain ⟨k,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
  exact programmed h a.secret k (valid a ha) (calls p E a.header k b) A _ false

noncomputable def advantage (μ : PMF Instance) (E : DEM) (A : Machine 2) (real : Bool) :=
  |(experiment h p μ E true A real [true]).toReal-(experiment h p μ E false A real [true]).toReal|

theorem challenge_gap (μ : PMF Instance) (valid : ∀ a ∈ μ.support,a.secret.length ≤ h.maxInput)
    (E : DEM) (A : Machine 2) :
    advantage h p μ E A true ≤ advantage h p μ E A false + 2*max (hit h p μ E true A) (hit h p μ E false A) := by
  have s := point h p μ valid E true A
  have t := point h p μ valid E false A
  unfold advantage
  have u := le_max_left (hit h p μ E true A) (hit h p μ E false A)
  have v := le_max_right (hit h p μ E true A) (hit h p μ E false A)
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp s).1,(abs_le.mp s).2,(abs_le.mp t).1,(abs_le.mp t).2,
    le_abs_self ((experiment h p μ E true A false [true]).toReal-(experiment h p μ E false A false [true]).toReal),
    neg_le_abs ((experiment h p μ E true A false [true]).toReal-(experiment h p μ E false A false [true]).toReal)]

end Foundations.HybridROMCPA
