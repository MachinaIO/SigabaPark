import Definitions.Def_Foundations_RevocationTreeHeaderMachine

/-!
# Random setup of the complete broadcast tree
Boneh–Shoup §5.6. The root comes first, then the left and right subtrees.
A sequential setup tape contains one fixed-width key per node in this order.
The transcript of this explicit coin machine has the same law as separately
sampling a fresh key for each node, including when the key width is zero.
-/
namespace Foundations.RevocationTree.Setup
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP GGMHM Cslib

def nodes : ℕ → List Word
  | 0 => [[]]
  | h+1 => [] :: ((nodes h).map (false :: ·) ++ (nodes h).map (true :: ·))

theorem nodes_length (h : ℕ) : (nodes h).length + 1 = 2^(h+1) := by
  induction h with
  | zero => rfl
  | succ h ih => simp only [nodes,List.length_cons,List.length_append,List.length_map]
                 rw [pow_succ _ (h+1)]
                 omega

theorem nodes_mem (h : ℕ) (w : Word) : w ∈ nodes h ↔ w.length ≤ h := by
  induction h generalizing w with
  | zero => simp [nodes, eq_comm]
  | succ h ih =>
    cases w with
    | nil => simp [nodes]
    | cons b ws => cases b <;> simp [nodes, List.mem_map,ih]

theorem nodes_nodup (h : ℕ) : (nodes h).Nodup := by
  induction h with
  | zero => simp [nodes]
  | succ h ih =>
    rw [nodes,List.nodup_cons,List.nodup_append]
    refine ⟨by simp,ih.map (fun _ _ e => (List.cons.inj e).2),ih.map (fun _ _ e => (List.cons.inj e).2),?_⟩
    intro w hw v hv eqv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
    cases eqv

noncomputable def bits (n : ℕ) : Machine := pM (coinsL 41 37 n) 0

theorem bits_run (n : ℕ) : (bits n).run [] = uniformWord n := by
  rw [bits, run_pM_law _ (lf_coinsL ..) _ _ (by decide),
    law_coinsL (by decide) n _ (by simp [inputStore]), PMF.map_comp]
  simp only [Function.comp_def,Function.update_self,inputStore, List.nil_append]
  change (BitString.uniformList n).map id = BitString.uniformList n
  exact PMF.map_id _

theorem bits_cost (n : ℕ) : (bits n).cost ≤ KM * (3*n+2)^2 := by
  simpa [bits,pcount_coinsL,Nat.add_assoc] using cost_pM_le _ (lf_coinsL (41 : Fin 42) 37 n) 0

def tableKey (h width : ℕ) (tape u : Word) : Word :=
  (tape.drop ((nodes h).idxOf u * width)).take width

noncomputable def tableMachine (h width : ℕ) : Machine := bits ((nodes h).length * width)

/-- Independent draws, in the same order as the supplied node list. -/
noncomputable def independent (width : ℕ) : List Word → PMF (List Word)
  | [] => PMF.pure []
  | _ :: us => (uniformWord width).bind fun k => (independent width us).map (k :: ·)

theorem independent_flat (width : ℕ) (us : List Word) :
    (independent width us).map List.flatten = uniformWord (us.length * width) := by
  induction us with
  | nil => simp [independent,uniformWord]
  | cons u us ih =>
    rw [List.length_cons,Nat.succ_mul, Nat.add_comm, show uniformWord (width + us.length * width) = _ from BitString.uniformList_add width (us.length * width),independent,PMF.map_bind]
    congr 1
    funext k
    change _ = (uniformWord (us.length * width)).map _
    rw [← ih,PMF.map_comp,PMF.map_comp]
    rfl

theorem key_length (h width : ℕ) (tape u : Word)
    (ht : tape ∈ ((tableMachine h width).run []).support) (hu : u.length ≤ h) :
    (tableKey h width tape u).length = width := by
  rw [tableMachine,bits_run] at ht
  have hl := BitString.length_of_mem_support_uniformList ht
  have hi := List.idxOf_lt_length_of_mem ((nodes_mem h u).mpr hu)
  have hspace := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hspace
  simp [tableKey,hl,Nat.min_eq_left (by omega : width ≤ (nodes h).length * width -
    (nodes h).idxOf u * width)]

/-- Semantic broadcast experiment using the two explicit random tape machines.
The calls to the wrapping and payload ciphers follow equation (5.35). -/
noncomputable def send (h : ℕ) (f : Leaf h → Bool) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (m : Word) : PMF Ciphertext :=
  ((tableMachine h p.keyLen).run []).bind fun tape =>
    ((bits q.keyLen).run []).bind fun k =>
      (wrap p I (tableKey h p.keyLen tape) k (cover h f)).bind fun hdr =>
        (Cipher.enc q J k m).map (hdr, ·)

theorem send_law (h : ℕ) (f : Leaf h → Bool) (p q : Cipher.Params) (I J : Impl Cipher.sig) (m : Word) :
    send h f p q I J m = (independent p.keyLen (nodes h)).bind fun ks =>
      encrypt h f p q I J (tableKey h p.keyLen ks.flatten) m := by
  rw [send,tableMachine,bits_run,bits_run,← independent_flat,PMF.bind_map]
  rfl

end Foundations.RevocationTree.Setup
