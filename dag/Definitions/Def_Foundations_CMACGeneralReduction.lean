import Definitions.Def_Foundations_CMACShortSecurity

/-! # Adaptive block-oracle evaluation of arbitrary single-key CMAC messages
A single zero-block call supplies both masks for every message. A subsequent
query costs one call per data block and returns the requested truncated tag. -/
namespace Foundations.CMACGeneralReduction
open SigabaNeo Cslib Crypto EncodedPRF PrefixCBCExpansion HashComposeMachineView
def data {n : ℕ} (hn : 0<n) (r : W) (s : Block n) (q : W) :=
  DualFinalMask.enc (fun b => PRF.wordFun n (CMACDoubling.keys r (PRF.funWord s) b))
    (StandardMACPadding.classes hn (CMACRawParts.readParts n hn q))
theorem prefix_size {n : ℕ} (hn : 0<n) (q : W) :
    (CMACRawParts.readParts n hn q).1.length*n≤q.length := by
  rw [CMACRawParts.readParts]
  split
  · next larger =>
    have h := prefix_size hn (q.drop n)
    simp only [List.length_drop] at h
    simp only [List.length_cons,Nat.succ_mul]
    omega
  · split <;> simp
termination_by q.length
decreasing_by simp;omega

theorem size {n : ℕ} (hn : 0<n) (r : W) (s : Block n) (q : W) :
    (data hn r s q).length≤q.length/n+1 := by
  have h := (Nat.le_div_iff_mul_le hn).2 (prefix_size hn q)
  have eq : (data hn r s q).length=(CMACRawParts.readParts n hn q).1.length+1 := by
    unfold data
    cases CMACRawParts.readParts n hn q with
    | mk l v => cases v <;> simp [StandardMACPadding.classes,DualFinalMask.enc,MaskedLastPrefix.encode]
  omega

def rawTag {n : ℕ} (hn : 0<n) (r : W) (w : ℕ) (g : Block n → Block n) (q : W) :=
  (PRF.funWord (cbcMacBlocks g 0 (data hn r (g 0) q))).take w

theorem implemented {n : ℕ} (hn : 0<n) (r : W) (w : ℕ) (g : Block n → Block n) (q : W) :
    CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q w=rawTag hn r w g q := by
  have z : CMACStandardMachine.zero n=PRF.funWord (0 : Block n) := by
    change List.replicate n false=List.ofFn (fun _ : Fin n => false);simp
  simp only [CMACCallerCorrect.tag,z,CBCFixedInputs.raw,PRF.wordFun_funWord,
    CMACStandardMachine.blocks,rawTag,data]
  exact congrArg (List.take w) (CBCKeyedBlocks.digest n g 0 _)

def body {n T : ℕ} (hn : 0<n) (r : W) (w : ℕ) (s : Block n) :
    Tree (Relay.WordLe T) W → Tree (Block n) (Block n)
  | .pure b => .pure b
  | .liftBind q k => chain (fun t => body hn r w s (k ((PRF.funWord t).take w))) (data hn r s q.val) 0

def reduction {n T : ℕ} (hn : 0<n) (r : W) (w : ℕ) (a : Tree (Relay.WordLe T) W) : Tree (Block n) (Block n) :=
  .liftBind 0 fun s => body hn r w s a

theorem law {n T : ℕ} (hn : 0<n) (r : W) (w : ℕ) (a : Tree (Relay.WordLe T) W) (g : Block n → Block n) :
    let h := fun q : Relay.WordLe T => CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val w
    let t := transcript g (reduction hn r w a)
    let u := transcript h a
    t.1=u.1 ∧ t.2.length≤1+(T/n+1)*u.2.length := by
  let h := fun q : Relay.WordLe T => rawTag hn r w g q.val
  have go (a : Tree (Relay.WordLe T) W) : (transcript g (body hn r w (g 0) a)).1=(transcript h a).1 ∧
      (transcript g (body hn r w (g 0) a)).2.length≤(T/n+1)*(transcript h a).2.length := by
    induction a with
    | pure b => exact ⟨rfl,by change 0≤_*0;simp⟩
    | liftBind q k ih =>
      have z := chain_law g (fun t => body hn r w (g 0) (k ((PRF.funWord t).take w))) (data hn r (g 0) q.val) 0
      have i := ih (h q)
      have l := (size hn r (g 0) q.val).trans (Nat.succ_le_succ (Nat.div_le_div_right q.property))
      refine ⟨z.1.trans i.1,?_⟩
      change (transcript g (chain _ _ _)).2.length≤(T/n+1)*((transcript h (k (h q))).2.length+1)
      rw [z.2,Nat.mul_succ]
      exact (Nat.add_le_add l i.2).trans_eq (Nat.add_comm ..)
  simp only [implemented]
  have b := go a
  refine ⟨b.1,?_⟩
  change (transcript g (body hn r w (g 0) a)).2.length+1≤1+(T/n+1)*(transcript h a).2.length
  omega
end Foundations.CMACGeneralReduction
