import Definitions.Def_Foundations_MACChallengeIDCachedGame
import Definitions.Def_Foundations_SigChallengeIDHostCertificate

/-! # Submit the complete native simulator output on the real MAC verification channel -/
namespace Foundations.MACChallengeIDSubmit
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open VerificationReplay (Signed)

def channel (i : Fin 3) : Fin 2 := Fin.lastCases 1 id i
noncomputable def driver (A : Machine 2) := OutQ.outQuery (ThresholdOracleClock.machine A) 1
noncomputable def ports (T L : ℕ) (i : Fin 3) := ThresholdForwardCall.routine (channel i) T L 0
noncomputable def machine (A : Machine 2) (L : ℕ) :=
  let D := driver A
  let H := ports D.time L
  InlineFwd.fwdMachine H D [] (∑ i,(H i).time) L

theorem verify_length (p : MAC.Params) (J : Impl MAC.sig) (k q : W) (u : Signed × Bool) :
    ∀ r∈(MAC.vqOracle p J k (1,q) u).support,r.1.length≤1 := by
  intro r hr
  simp (config:={decide:=true}) only [MAC.vqOracle,MAC.signOp,ite_false] at hr
  repeat' split at hr
  all_goals first
    | obtain ⟨b,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; simp [encBit]
    | obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; simp

theorem submit {U : Type} (O : Fin 2 × W → StateT U PMF W) (A : Machine 2) (L : ℕ)
    (bound : ∀ q u,∀ r∈(O q u).support,r.1.length≤L)
    (bit : ∀ q u,∀ r∈(O (1,q) u).support,r.1.length≤1) (x : W) (u : U) :
    (machine A L).runWith O x u=(A.runWith O x u).bind fun r => O (1,r.1) r.2 := by
  let D := driver A
  let H := ports D.time L
  let S (q : Fin 3 × W) := O (channel q.1,q.2)
  let joint (q : Fin 3 × W) : StateT (Unit × U) PMF W := fun t =>
    (S q t.2).map fun r => (r.1,(),r.2)
  let enc (_ : Unit) : W := []
  have phys (i : Fin 3) (b : W) (s : Unit) (hb : b.length≤D.time) (_ : True) :
      Relay.FwdRuns O (H i) (Inline.layout b [] (enc s)) (fun t =>
        (joint (i,b) (s,t)).map fun r => (Inline.layout b r.1 (enc r.2.1),r.2.2)) := by
    convert ThresholdForwardCall.runs O (channel i) D.time L 0 b [] hb (Nat.zero_le _) using 1 <;> try rfl
    funext t
    simp only [joint,S,PMF.map_comp,Function.comp_apply,enc]
    apply Probability.PMF.map_congr_on_support
    intro r hr
    simp [List.take_of_length_le (bound _ _ r hr)]
  have inv (i : Fin 3) (b : W) (s : Unit) (t : U) (_ : b.length≤D.time) (_ : True) :
      ∀ r∈(joint (i,b) (s,t)).support,True ∧ r.1.length≤L := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨trivial,bound _ _ y hy⟩
  have law := InlineFwd.runWith_fwdMachine H D [] _ L O enc (fun _ => True) joint
    (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le ((H j).time)) (Finset.mem_univ i))
    phys inv () trivial rfl x u
  have erase := SchnorrID.runWith_stateMap_inv joint S Prod.snd (fun _ => True)
    (fun q s _ => by simp [joint,PMF.map_comp,Function.comp_def];exact (PMF.map_id _).symm)
    (fun _ _ _ _ _ => trivial) (D.machine.runOracle D.time x) ((),u) trivial
  change D.runWith S x u = (D.runWith joint x ((),u)).map (fun r => (r.1,r.2.2)) at erase
  rw [←erase] at law
  refine law.trans ?_
  have orig : (fun q : Fin 2 × W => S (q.1.castSucc,q.2))=O := by funext q; simp [S,channel]
  have final (b : W) : S (Fin.last 2,b)=O (1,b) := rfl
  have halt := ThresholdOracleClock.halts A O x u
  dsimp only [D];rw [driver,OutQ.runWith_outQuery _ _ _ _ _ (by rwa [orig]) (fun b t => by rw [final];exact bit b t),
      orig,ThresholdOracleClock.law]
  simp only [final]

theorem experiment (p : MAC.Params) (J : Impl MAC.sig) (A : Machine 2) :
    MAC.vqExp p J (machine A ((J.machine MAC.Alg.sign).time+1)) =
      (uniformWord p.keyLen).bind fun k =>
        ((A.runWith (MAC.vqOracle p J k) (MAC.paramsWord p) ([],false)).bind fun r =>
          MAC.vqOracle p J k (1,r.1) r.2).map fun r => r.2.2 := by
  unfold MAC.vqExp
  congr 1
  funext k
  apply congrArg
  apply submit _ _ _ _ (verify_length p J k)
  rintro ⟨i,q⟩ u r hr
  fin_cases i
  · exact (MACChallengeIDCachedGame.sign_length p J k q u r hr).trans (Nat.le_succ _)
  · exact (verify_length p J k q u r hr).trans (by omega)

end Foundations.MACChallengeIDSubmit
