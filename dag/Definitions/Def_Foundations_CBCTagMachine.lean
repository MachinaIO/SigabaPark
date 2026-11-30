import Definitions.Def_Foundations_CBCTagTape

/-! # Framed input, output and uniform clock-plus-description bound for CBC-MAC -/
namespace Foundations.CBCTagMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM CBC CBCI CBCChain CBCTagTape MerkleBounds

def entryP (q : BlockCipher.Params) (B : ℕ) : Prog 42 :=
  .prim (.copy 4 3) ⨾ putW 3 (List.replicate q.blockLen false) ⨾ pack true q B

noncomputable def entry (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) :=
  let B := cap p q L
  parseM [1,2,3] (entryP q B) B B

theorem shape (q : BlockCipher.Params) (B : ℕ) : (entryP q B).LoopFree ∧ (entryP q B).CoinFree := by
  exact ⟨⟨trivial,loopFree_putW ..,(pack_shape ..).1⟩,by
    have a := (pack_shape true q B).2
    have b := coinFree_putW (3:Fin 42) (List.replicate q.blockLen false)
    simp only [Prog.CoinFree] at *
    simp [entryP,Prog.coinFreeB, *]⟩

theorem entry_run (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (k m : List Bool)
    (hk : k.length=q.keyLen) (hm : m.length ≤ L*q.blockLen) :
    (entry p q L).run (encodeTuple [Cipher.paramsWord p,k,m]) =
      PMF.pure (state true q k (List.replicate q.blockLen false) m []) := by
  obtain ⟨hr,hp,hpw,hkey,hb,_,hL⟩ := component_bounds p q L
  have hh : (encodeTuple [Cipher.paramsWord p,k,m]).length ≤ cap p q L := by rw [PRFMAC.length_three,cap];omega
  rw [entry,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro w hw; simp at hw;rcases hw with rfl|rfl|rfl <;> unfold cap <;> omega) hh]
  congr 1
  simp only [entryP,run_seq,run_prim,Prim.apply,run_putW,cap]
  rw [pack_run true q _ _ (by simp [ld,updApp,Function.update_apply]) (by simp [ld,updApp,Function.update_apply])
    (by simp [ld,updApp,Function.update_apply]) hp (by simpa [ld,updApp,Function.update_apply,hk] using hkey)
    (by simpa [Function.update_apply] using hb) (by simp [ld,updApp,Function.update_apply];omega)
    (by simp [ld,updApp,Function.update_apply]) hr]
  simp [ld,updApp,Function.update_apply]

noncomputable def machine (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (G : Machine) :=
  (entry p q L).andThenLin (roundsM p q L L G)

theorem law (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (G : Machine)
    (k : List Bool) (hk : k.length=q.keyLen) (hn : 0<q.blockLen) (f : List Bool → List Bool)
    (hf : ∀ x : List Bool,x.length=q.blockLen → G.run (encodeTuple [pwB q,k,x]) =
      PMF.pure (MultiTapeTM.frame (f x)) ∧ (f x).length=q.blockLen)
    (xs : List (List Bool)) (hx : ∀ x ∈ xs,x.length=q.blockLen) (hl : xs.length ≤ L) :
    (machine p q L G).run (encodeTuple [Cipher.paramsWord p,k,xs.flatten]) =
      PMF.pure (encodeTuple [digest f (List.replicate q.blockLen false) xs]) := by
  rw [machine,Machine.run_andThenLin,entry_run p q L k xs.flatten hk (by rw [length_flatten_of _ _ hx];gcongr),PMF.pure_bind]
  apply rounds_law p q L L k hk G f (fun _ => hf) (fun _ => hn)
    (⟨List.replicate q.blockLen false,xs,[]⟩ : Data) _ hl
  exact ⟨by simp,hl,hx,by simpa [Nat.succ_mul] using
    (Nat.mul_le_mul_right q.blockLen hl).trans (Nat.le_add_right (L*q.blockLen) q.blockLen)⟩

theorem cost (p : Cipher.Params) (q : BlockCipher.Params) (L : ℕ) (G : Machine) :
    (machine p q L G).cost ≤ factor p q L * G.cost^6 := by
  let B := cap p q L
  let A := glueBound q B
  have hi : (entry p q L).cost ≤ A := by
    apply (cost_parseM_le [1,2,3] (shape q B).1 B B).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change B + 3*(8*B+2)+(entryP q B).pcount+2 ≤ 200*(B+(pwB q).length+q.blockLen+1)
    simp [entryP,pack,pcount,Prog.nop,pcount_frmL,pcount_putW,pcount_rdN,pcount_mvL];omega
  have hf : (finish p q L).cost ≤ A := by
    apply (cost_parseM_le fields (lf_frmL 41 B [3]) B B).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change B+5*(8*B+2)+(frmL 41 B [3]).pcount+2 ≤ 200*(B+(pwB q).length+q.blockLen+1)
    rw [pcount_frmL];simp;omega
  have hs := (glue_cost true p q L).2.1
  have hc : MLoop.loopC (stepM true p q L) (finish p q L) B L ≤ KL*(B+L+A+A+1)^8 := by
    apply (GGMHM.loopC_le (stepM true p q L) (finish p q L) B L).trans
    apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
    change (stepM true p q L).cost ≤ A at hs
    omega
  calc
    _ ≤ _ := Machine.cost_andThenLin_le_mul (entry p q L) (roundsM p q L L G)
    _ ≤ 500000*A*(MLoop.loopC (stepM true p q L) (finish p q L) B L * G.cost^6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) (MLoop.cost_loopMachine_le_pow ..)
    _ ≤ 500000*A*((KL*(B+L+A+A+1)^8)*G.cost^6) := by gcongr
    _ = _ := by unfold factor;dsimp [A,B];ring

end Foundations.CBCTagMachine
