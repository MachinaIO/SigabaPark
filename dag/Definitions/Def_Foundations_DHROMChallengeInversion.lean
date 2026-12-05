import Definitions.Def_Foundations_ROMKDFRecorderCost
import Definitions.Def_Foundations_ReceiverDHReduction
import CslibFrontier.Probability.PMF.EventBind

/-! # Compiled DH challenge inversion from a signcryption hash query
The challenge supplies the two public group encodings directly as the input
of the ROM client. A closed clocked machine runs the client, records its
actual adaptive public queries, selects a frame and returns its secret field.
The same attacker can be used in the one- and two-port DH games. -/
namespace Foundations.DHROMChallengeInversion
open SigabaNeo Cslib ROM DLog DHSigncryptionROM ROMKDF ROMKDF.Recorder
open scoped ENNReal

noncomputable def word (h : ROM.Params) (A : Machine 1) (j slot : ℕ) :=
  (SlotTape.single (core h A) j).andThenLin (SlotTape.machine (LogPort.cap A.time) slot)
noncomputable def unary (h : ROM.Params) (A : Machine 1) (j slot : ℕ) :=
  ReceiverDHReduction.machine (word h A j slot)
noncomputable def binary (h : ROM.Params) (A : Machine 1) (j slot : ℕ) :=
  ReceiverDHReduction.machine (unary h A j slot)
noncomputable def logLaw (h : ROM.Params) (A : Machine 1) (input : Word) :=
  (A.runWith (fun q => ROM.hash h true q.2) input empty).map (fun z => z.2.publicLog)

open SigabaNeo.Inline GGMRoutine ROMKDF.CacheEncoding SigabaNeo.Tape Turing
private theorem node_runs {σ : Type} (L E : ℕ) (M : Machine) (en : σ → Word)
    (F : Word → σ → PMF (Word × σ)) (q : Word) (s : σ) (hq : q.length≤L) (he : (en s).length≤E)
    (hlaw : M.run (encodeTuple [q,en s]) = (F q s).map (fun z => encodeTuple [z.1,en z.2])) :
    (node L E M).Runs (layout q [] (en s)) ((F q s).map fun z => layout q z.1 (en z.2)) := by
  have h := runsIn_routM L E M (tT L E M) q (en s) he
  rw [List.take_of_length_le (hq.trans (Nat.le_succ _)),hlaw,PMF.map_comp] at h
  have key : (F q s).map ((fun w => EtMR.G M q (Prog.run (stC (NN L E M))
        (Function.update (vA q (en s)) 41 w))) ∘ fun z => encodeTuple [z.1,en z.2]) =
      (F q s).map (fun z => layout q z.1 (en z.2)) := by
    apply Probability.PMF.map_congr_on_support
    intro z hz
    have hw : encodeTuple [z.1,en z.2] ∈ (M.run (encodeTuple [q,en s])).support := by
      rw [hlaw]; exact (PMF.mem_support_map_iff ..).mpr ⟨z,hz,rfl⟩
    have ht := ElGamalM.length_le_time_of_mem M _ _ hw
    rw [len_pair] at ht
    simp only [Function.comp_apply]
    rw [run_stC (NN L E M) _ _ z.1 (en z.2) (by unfold NN;omega) (by unfold NN;omega),← EtMR.layout_G]
  rw [key] at h
  exact h

private theorem handles (h : ROM.Params) (A : Machine 1) :
    Handles (LogPort.machine A) (ports h A) (BoundedHost.host h (calls A) A.time)
      (enc (calls A)) (BoundedHost.Good h (calls A) (limit A)) (clock h A) (replyCap h A) := by
  constructor
  · intro o
    fin_cases o
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  · intro o q s hq ok
    fin_cases o
    · exact node_runs (limit A) (space h A) (lookup h A) (enc (calls A))
        (fun w => BoundedHost.hash h (calls A) w) q s hq (size _ _ _ _ ok)
        (HashHandler.law h (calls A) (limit A) q s (hq.trans (Nat.le_succ _)) ok)
    · apply node_runs (limit A) (space h A) (read h A) (enc (calls A))
        (fun _ st => PMF.pure ((log st).take (LogPort.cap A.time),st)) q s hq (size _ _ _ _ ok)
      rw [PMF.pure_map]
      exact ReadHandler.law h (calls A) (limit A) A.time q s (hq.trans (Nat.le_succ _)) ok
  · intro o q s hq ok r hr
    unfold BoundedHost.host at hr
    split at hr
    · obtain ⟨good,le⟩ := BoundedHost.step h (calls A) (limit A) q s hq ok r hr
      exact ⟨good,le.trans (Nat.le_add_right ..)⟩
    · rw [PMF.mem_support_pure_iff] at hr
      subst r; exact ⟨ok,(List.length_take_le ..).trans (Nat.le_add_left ..)⟩

theorem recorder (h : ROM.Params) (A : Machine 1) (input : Word) :
    (core h A).run input=(logLaw h A input).map encodeTuple := by
  rw [core,Machine.run_inlineOracle _ _ _ _ _ _ _ (handles h A) empty (BoundedHost.initial ..),
    BoundedHost.output,logLaw,PMF.map_comp]
  rfl

theorem wordLaw (h : ROM.Params) (A : Machine 1) (j slot : ℕ) (input : Word) :
    (word h A j slot).run input=(logLaw h A input).bind fun l =>
      (SlotTape.machine (LogPort.cap A.time) slot).run (l.getD j []) := by
  rw [word,SlotTape.single,Machine.run_andThenLin,Machine.run_andThenLin,recorder,PMF.bind_map,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro l hl
  have mem : encodeTuple l ∈ ((core h A).run input).support := by
    rw [recorder]
    exact (PMF.mem_support_map_iff ..).mpr ⟨l,hl,rfl⟩
  dsimp only [Function.comp_apply]
  rw [SlotTape.law _ _ _ (ElGamalM.length_le_time_of_mem _ _ _ mem),PMF.pure_bind]

abbrev Row := ℕ × ℕ × List Word
noncomputable def rows (h : ROM.Params) (A : Machine 1) (G : GroupDesc) : PMF Row :=
  G.expLaw.bind fun a => G.expLaw.bind fun b =>
    (logLaw h A (encodeTuple [G.elt a,G.elt b])).map fun l => (a,b,l)
noncomputable def attempt (G : GroupDesc) (T j slot : ℕ) (r : Row) :=
  ((SlotTape.machine (LogPort.cap T) slot).run (r.2.2.getD j [])).map fun w => (w,shared G r.1 r.2.1)

theorem games (h : ROM.Params) (G : GroupDesc) (A : Machine 1) (j slot : ℕ) :
    let μ := (rows h A G).bind (attempt G A.time j slot)
    challenge G (fun _ b _ => b) (unary h A j slot)=μ ∧
    challenge G (fun a b o => if o=0 then a else b) (binary h A j slot)=μ := by
  dsimp only
  constructor <;>
    simp [challenge,unary,binary,ReceiverDHReduction.machine_law,LamportR.runWith_closed,wordLaw,
      rows,attempt,PMF.map,PMF.bind_bind,PMF.bind_map,PMF.map_bind,PMF.bind_pure_comp,PMF.map_comp,Function.comp_def]

def coordinateAt (G : GroupDesc) (pre post : ℕ → ℕ → List Word) (r : Row) :=
  encodeTuple (pre r.1 r.2.1 ++ shared G r.1 r.2.1 :: post r.1 r.2.1)

theorem extracted (h : ROM.Params) (G : GroupDesc) (A : Machine 1)
    (pre post : ℕ → ℕ → List Word) (slot : ℕ) (field : ∀ a b,(pre a b).length=slot) (j : ℕ) :
    let μ := rows h A G
    prob μ (fun r => r.2.2[j]?=some (coordinateAt G pre post r)) ≤
      prob (challenge G (fun _ b _ => b) (unary h A j slot)) (fun z => z.1=z.2) := by
  intro μ
  rw [(games h G A j slot).1]
  let E := fun r : Row => r.2.2[j]?=some (coordinateAt G pre post r)
  have t := Probability.PMF.toOuterMeasure_bind_ge_mul μ (attempt G A.time j slot) {r | E r}
    {z | z.1=z.2} (s₁:=prob μ E) (s₂:=1) (by positivity) le_rfl
  rw [mul_one] at t
  apply t
  rintro ⟨a,b,l⟩ hm yes
  have hit : l[j]?=some (coordinateAt G pre post (a,b,l)) := yes
  have mem := List.mem_of_getElem? hit
  have supp : l∈(logLaw h A (encodeTuple [G.elt a,G.elt b])).support := by
    simp only [μ,rows,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hm
    obtain ⟨_,_,_,_,_,hl,eq⟩ := hm
    cases eq
    exact hl
  obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp supp
  have bound : (coordinateAt G pre post (a,b,z.2.publicLog)).length≤LogPort.cap A.time :=
    (SchnorrID.length_le_encodeTuple_of_mem mem).trans (LogPort.log_word_bound h A _ z hz)
  have get : z.2.publicLog.getD j []=coordinateAt G pre post (a,b,z.2.publicLog) := by
    simp [List.getD_eq_getElem?_getD,hit]
  simp only [attempt,get,coordinateAt] at *
  rw [SlotTape.law _ _ _ bound,PMF.pure_map]
  simp [←field a b,List.getD_eq_getElem?_getD]

end Foundations.DHROMChallengeInversion
