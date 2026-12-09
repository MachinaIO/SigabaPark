import Definitions.Def_Foundations_RejectionCPAMachine

/-! Explicit polynomial overhead of the CPA simulation. The public message
space contributes the sum of its allowed lengths plus one per length. No
constant depends on security bits or on the simulated machine. -/
namespace Foundations.RejectionCPA
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine RejectionAdmission

def weight (ns : List ℕ) := (ns.map (·+1)).sum

theorem test_count (ts : Pattern) : (test ts).pcount ≤ 6*ts.length+4 := by
  induction ts with
  | nil => decide
  | cons t ts ih => rcases t with _ | (_|_) <;> simp [test,pcount] <;> omega

theorem cell_length (n : ℕ) : (cells n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cells,ih]; omega

theorem search_count (ns : List ℕ) : (search ns).pcount ≤ 32*weight ns+1 := by
  induction ns with
  | nil => decide
  | cons n ns ih =>
    have := test_count (pairPattern n)
    have hl : (pairPattern n).length = 4*n+2 := by simp [pairPattern,cell_length]; omega
    rw [hl] at this
    simp [search,pcount,Prog.nop,weight] at ih ⊢
    omega

theorem room_count (n W : ℕ) : (room W n).pcount ≤ n*(8*W+6)+1 := by
  induction n with
  | zero => simp [room,pcount]
  | succ n ih => simp only [room,pcount,ElGamalM.pcount_rdN]; rw [Nat.succ_mul n]; omega

def countBound (p : Cipher.Params) (T L : ℕ) :=
  64 * (weight (p.msgLens.sort (· ≤ ·))+1) + 32*(T+1)*(L+1) +
    16*(logCap T L + L + T + 1) + 32

theorem counts (p : Cipher.Params) (one : Bool) (T L : ℕ) :
    (pre p one T L).pcount ≤ countBound p T L ∧
    (post L (logCap T L)).pcount ≤ countBound p T L ∧
    (RejectionTape.program (L+1) T).pcount ≤ countBound p T L := by
  have ha := search_count (p.msgLens.sort (· ≤ ·))
  have hr := room_count (slots one T) (L+1)
  have hv : slots one T ≤ T := by cases one <;> simp [slots]
  have hr' := hr.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hv) 1)
  obtain ⟨hp,hs⟩ := RejectionForward.pcounts T L (logCap T L)
  simp only [pre,check,approved,denied,post,pcount,Prog.nop,hp,hs,DHM.pcount_emitW,
    RejectionTape.count,List.length_cons,List.length_replicate]
  unfold countBound RejectionForward.prepCount RejectionForward.saveCount
  constructor
  · nlinarith
  constructor <;> nlinarith

def timeCap (p : Cipher.Params) (T L : ℕ) :=
  2*RejectionForward.work (countBound p T L) (RejectionForward.cap T L (logCap T L)) + queryTime T L

theorem time_bound (p : Cipher.Params) (one : Bool) (T L : ℕ) :
    limit p one T L ≤ timeCap p T L := by
  obtain ⟨h1,h2,h3⟩ := counts p one T L
  let c := countBound p T L
  let M := RejectionForward.cap T L (logCap T L)
  have h (u : Prog 6) (hu : u.LoopFree) (hn : u.pcount ≤ c) :
      u.timeBoundT (fun _ => M) ≤ RejectionForward.work c M :=
    (timeBoundT_le_pcount u hu _ (fun _ => le_refl M)).trans
      (Nat.mul_le_mul hn (by omega))
  have a := h _ (pre_lf ..) h1
  have b := h _ (post_lf ..) h2
  have hb : logCap T L ≤ M := by unfold M RejectionForward.cap; omega
  rw [RejectionTape.count] at h3
  have d : RejectionTape.clock (L+1) T (logCap T L) ≤ RejectionForward.work c M :=
    Nat.mul_le_mul h3 (by omega)
  change max (_ + _ + _) _ ≤ 2*RejectionForward.work c M + queryTime T L
  exact max_le (by change (pre p one T L).timeBoundT (fun _ => M) + queryTime T L +
                     (post L (logCap T L)).timeBoundT (fun _ => M) ≤ _; omega) (by omega)

def factor (p : Cipher.Params) (T Tₑ : ℕ) :=
  let L := Tₑ+1
  let Z := 180*countBound p T L + 40
  (24 * (360*3^9*(Z+4)*(50+Z) + (timeCap p T L+2*L+30)) + 1)*6

set_option maxHeartbeats 600000 in
theorem costFactor_le (p : Cipher.Params) (one : Bool) (T Tₑ : ℕ) :
    costFactor p one T Tₑ ≤ factor p T Tₑ := by
  let L := Tₑ+1
  let B := logCap T L
  let C := countBound p T L
  obtain ⟨a,b,d⟩ := counts p one T L
  have h1 : Fintype.card (encHandler p one T L B).State ≤ 120*C+12 := by
    rw [encHandler,states_seqQ]
    change (pre p one T L).size + 12 + (post L B).size ≤ _
    have h := DHM.size_le_of_loopFree (pre_lf p one T L)
    have h' := DHM.size_le_of_loopFree (post_lf L B)
    dsimp [C,B] at *
    omega
  have h2 : Fintype.card (RejectionTape.routine (L+1) T B).State ≤ 60*C := by
    rw [RejectionTape.count] at d
    exact (RejectionTape.resource_states _ _ _).trans (Nat.mul_le_mul_left _ d)
  let H := handlers p one T L
  let z := 1 + ∑ o, (9 + (InlineFwd.H₀ H o).states)
  let Z := 180*C+40
  have hz : z ≤ Z := by
    have hs (o : Fin 2) : (InlineFwd.H₀ H o).states = Fintype.card (H o).State + 1 := by
      show Fintype.card (Option (H o).State) = _
      exact Fintype.card_option
    simp only [z,Fin.sum_univ_two,hs]
    simp [H,handlers,B] at h1 h2 ⊢
    unfold Z
    omega
  have hsz : Nat.size z ≤ Z := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hz
  have hD : linDescFactor (InlineFwd.H₀ H) ≤ 360*3^9*(Z+4)*(50+Z) := by
    change 360*3^9*(z+4)*(50+Nat.size z) ≤ _
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have ht := time_bound p one T L
  change (InlineFwd.chanFactor 1 * (linDescFactor (InlineFwd.H₀ H) +
    (limit p one T L + 2*L+4*2+22)) + (2*0+1)) * InlineFwd.wsFactor 0 ≤ _
  have hc : InlineFwd.chanFactor 1 ≤ 24 := by decide
  have hw : InlineFwd.wsFactor 0 = 6 := by decide
  rw [hw]
  change _ ≤ (24*(360*3^9*(Z+4)*(50+Z)+(timeCap p T L+2*L+30))+1)*6
  exact Nat.mul_le_mul_right 6 (Nat.add_le_add_right (Nat.mul_le_mul hc (by omega)) 1)

end Foundations.RejectionCPA
