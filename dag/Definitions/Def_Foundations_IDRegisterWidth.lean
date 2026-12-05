import Definitions.Def_Foundations_IDSessionSpace
/-! # Polynomial widths for the serialized session bank and result words -/
namespace Foundations.IDRegisterWidth
open SigabaNeo Cslib Turing.MultiTapeTM IDHostCircuit IDNormalSlot IDResumeRegisters IDSessionSpace
open SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM
def cap (r h T U : ℕ) := 16*(r+1)*(8*T+4*h+U+20)
theorem frames (l : List W) (N : ℕ) (fit : ∀ w∈l,w.length≤N) :
    (encodeTuple l).length≤l.length*(2*N+1) := by
  induction l with
  | nil => simp [encodeTuple_nil]
  | cons w t ih =>
    have b := ih (fun x hx => fit x (List.mem_cons_of_mem _ hx))
    have a := fit w List.mem_cons_self
    simp only [encodeTuple_cons,List.length_append,Prog.length_frame,List.length_cons,Nat.succ_mul]
    ring_nf at b ⊢
    omega
private theorem rowWidth {h : ℕ} (T : ℕ) (s : Slot h) (hs : small T s) :
    (IDRequestRoute.slot s).length≤8*T+4*h+14 := by
  cases s with
  | unused => simp [IDRequestRoute.slot]
  | pending t c =>
    change t.length≤T at hs
    simp [IDRequestRoute.slot,GGM.length_encodeTuple'];omega
  | closed t c z =>
    obtain ⟨ht,hz⟩ := hs
    cases z with
    | none => simp [IDRequestRoute.slot,GGM.length_encodeTuple'];omega
    | some z =>
      have v := hz z rfl
      simp [IDRequestRoute.slot,GGM.length_encodeTuple'];omega
theorem space {r h : ℕ} (T U : ℕ) (s : IDSessionResume.State r h) (hs : Inv T U s) :
    (word s).length≤cap r h T U := by
  have a := frames (List.ofFn fun j => IDRequestRoute.slot (s.1.1.2 j)) (8*T+4*h+14) (by
    intro w hw; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw;exact rowWidth T _ (hs.rows j))
  simp only [List.length_ofFn] at a
  have l := frames (s.2.map entry) (2*T+2*h+2) (by
    intro w hw;obtain ⟨⟨t,c⟩,mem,rfl⟩ := List.mem_map.mp hw;have z := hs.hist _ mem
    simpa only [entry,GGMRoutine.len_pair,List.length_ofFn] using (by dsimp at z;omega : 2*t.length+2*h+2≤2*T+2*h+2))
  simp only [List.length_map] at l
  have count := hs.count
  have lt : s.2.length≤r := by omega
  have hl := l.trans (Nat.mul_le_mul_right _ lt)
  have supply := hs.supply
  rw [word,GGM.length_encodeTuple']
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.length_cons,List.length_nil,List.length_singleton,bank,cap]
  nlinarith
theorem reply {r h : ℕ} (T U : ℕ) (g : W → W → W → Prop) (ch : Fin 4) (q : W) (s : IDSessionResume.State r h)
    (c : IDNamedFork.C h) (hs : Inv T U s) : (IDSessionResume.next g ch q s c).1.length≤U+2*h+4 := by
  obtain ⟨⟨⟨active,slots⟩,ts⟩,log⟩ := s
  have supply := hs.supply
  change (encodeTuple ts).length≤U at supply
  have hh : (ts.headD []).length≤U := by
    cases ts with
    | nil => simp
    | cons w ts => exact (Cascade.PacketRoute.field_len _ _ (List.mem_cons_self ..)).trans supply
  unfold IDSessionResume.next
  dsimp only
  split
  · split <;> simp_all <;> omega
  split
  · simp
  split
  · split
    · simp
    next j m eq =>
      split
      · split <;> simp [openReply,GGMRoutine.len_pair] <;> omega
      · cases st : slots j with
        | unused | closed => simp [finish]
        | pending t d => cases z : SchnorrID.finZ m <;> simp [finish,z,encBit] 
  · simp
end Foundations.IDRegisterWidth
