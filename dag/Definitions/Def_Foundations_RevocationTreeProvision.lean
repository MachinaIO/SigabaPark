import Definitions.Def_Foundations_RevocationTreeDeviceInput
import Definitions.Def_Foundations_RevocationTreeSender

/-! # Provisioning a device from the setup tape
The device receives exactly the root-to-leaf array. Each public node index is
compiled as a skip length. The tape program contains no setup key values.
-/
namespace Foundations.RevocationTree.Provision
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib GGMHM GlueP

def labels (pre : Word) : Word → List Word
  | [] => [pre]
  | b::bs => pre :: labels (pre++[b]) bs

theorem label_fit (pre a : Word) (u : Word) (hu : u ∈ labels pre a) :
    u.length ≤ pre.length+a.length := by
  induction a generalizing pre with
  | nil => simpa [labels] using (show u = pre by simpa [labels] using hu) ▸ (Nat.le_refl pre.length)
  | cons b a ih =>
    rcases List.mem_cons.mp hu with rfl | ht
    · simp
    · have hh := ih (pre++[b]) ht
      simp at hh ⊢
      omega

theorem path_length (h : ℕ) (x : Leaf h) : (path h x).length = h := by
  induction h with
  | zero => rfl
  | succ h ih => obtain ⟨b,x⟩ := x; simp [path,ih]

theorem labels_count (pre a : Word) : (labels pre a).length = a.length+1 := by
  induction a generalizing pre with
  | nil => rfl
  | cons b a ih => simp [labels,ih]

def prog (w : ℕ) : List ℕ → Prog 42
  | [] => nop 41
  | i::is => .prim (.copy 1 0) ⨾ dropL 1 (i*w) ⨾ mvL 41 1 w ⨾ prog w is

theorem flags (w : ℕ) (is : List ℕ) : (prog w is).LoopFree ∧ (prog w is).CoinFree := by
  induction is with
  | nil => exact ⟨trivial,rfl⟩
  | cons i is ih =>
    have hd := cf_dropL (1:Fin 42) (i*w)
    have hm := cf_mvL (41:Fin 42) 1 w
    obtain ⟨hl,hc⟩ := ih
    simp only [Prog.CoinFree] at *
    simp [prog,Prog.LoopFree,Prog.coinFreeB,lf_dropL,lf_mvL, *]

theorem run_prog (h w : ℕ) (pre a : Word) (s : Store 42) :
    run (prog w (Sender.indices h (labels pre a))) s 41 =
      s 41 ++ Device.pathKeys (Setup.tableKey h w (s 0)) pre a := by
  induction a generalizing pre s with
  | nil =>
    simp [prog,Sender.indices,labels,run_seq,run_prim,Prim.apply,run_nop,
      run_dropL,run_mvL (by decide : (41:Fin 42) ≠ 1),Function.update_apply,Device.pathKeys,Setup.tableKey]
  | cons b a ih =>
    change run (.prim (.copy 1 0) ⨾ dropL 1 ((Setup.nodes h).idxOf pre*w) ⨾ mvL 41 1 w ⨾
      prog w (Sender.indices h (labels (pre++[b]) a))) s 41 = _
    simp only [run_seq,run_prim,Prim.apply,run_dropL,run_mvL (by decide : (41:Fin 42) ≠ 1)]
    rw [ih]
    simp [Device.pathKeys,Setup.tableKey,Function.update_apply,List.append_assoc]

noncomputable def machine (h w : ℕ) (x : Leaf h) :=
  boundedM (prog w (Sender.indices h (labels [] (path h x)))) ((Setup.nodes h).length*w)

theorem machine_run (h w : ℕ) (x : Leaf h) (t : Word) (ht : t.length = (Setup.nodes h).length*w) :
    (machine h w x).run t = PMF.pure (Device.pathKeys (Setup.tableKey h w t) [] (path h x)) := by
  rw [machine,run_boundedM _ (flags ..).1 (flags ..).2, List.take_of_length_le (by omega)]
  simp [run_prog,inputStore]

theorem count (w A : ℕ) (is : List ℕ) (hi : ∀ i ∈ is,i ≤ A) :
    pcount (prog w is) ≤ is.length*(A*w+2*w+3)+1 := by
  induction is with
  | nil => simp [prog,nop,pcount]
  | cons i is ih =>
    have hs := ih (fun j hj => hi j (.tail _ hj))
    have hi' := Nat.mul_le_mul_right w (hi i (.head ..))
    simp only [prog,pcount,pcount_dropL,pcount_mvL,List.length_cons,Nat.succ_mul is.length];omega

def costBound (h w : ℕ) :=
  let A := (Setup.nodes h).length
  (KM + 6*3^42*65*241)*(A*w+(h+1)*(A*w+2*w+3)+3)^2

theorem machine_cost (h w : ℕ) (x : Leaf h) : (machine h w x).cost ≤ costBound h w := by
  apply (cost_boundedM_le _ (flags ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have H := count w (Setup.nodes h).length (Sender.indices h (labels [] (path h x))) (by
    intro i hi; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi;exact List.idxOf_le_length)
  simp only [Sender.indices,List.length_map,labels_count,path_length] at H ⊢
  omega

end Foundations.RevocationTree.Provision
