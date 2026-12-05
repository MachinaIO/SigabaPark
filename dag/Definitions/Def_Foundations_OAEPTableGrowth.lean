import Definitions.Def_Foundations_OAEPChecksumGames

/-! # Table growth of the masking algorithms
Each bounded oracle call contributes at most one entry. Sampling,
public evaluation, canonical parsing and image checks preserve the
table. Bounds count entries even when programming overwrites an address. -/
namespace Foundations.OAEPTableGrowth
open SigabaNeo Cslib ROM OAEPGuardedGame OAEPPlusROM

def Adds {α : Type} (G : ROM.Game α) (n : ℕ) :=
  ∀ st a,a∈(G st).support → a.2.table.length≤st.table.length+n

theorem ret {α : Type} (x : α) : Adds (pure x) 0 := by
  intro st a ha
  obtain rfl : a=(x,st) := (PMF.mem_support_pure_iff ..).mp ha
  simp

theorem lift {α : Type} (μ : PMF α) : Adds (StateT.lift μ) 0 := by
  intro st a ha
  change a∈(μ.bind fun x => PMF.pure (x,st)).support at ha
  obtain ⟨_,_,ha⟩ := (PMF.mem_support_bind_iff ..).mp ha
  obtain rfl := (PMF.mem_support_pure_iff ..).mp ha
  simp

theorem seq {α β : Type} {P : ROM.Game α} {F : α → ROM.Game β} {n k : ℕ}
    (h : Adds P n) (f : ∀ a,Adds (F a) k) : Adds (P >>= F) (n+k) := by
  intro st a ha
  obtain ⟨⟨x,s⟩,hx,ha⟩ := (PMF.mem_support_bind_iff ..).mp ha
  have h₁ := h st (x,s) hx
  have h₂ := f x s a ha
  dsimp only at h₁;omega

theorem mono {α : Type} {P : ROM.Game α} {n k : ℕ} (h : Adds P n) (le : n≤k) : Adds P k :=
  fun st a ha => (h st a ha).trans (Nat.add_le_add_left le _)

theorem hash (p : ROM.Params) (isPublic : Bool) (key : Word) : Adds (ROM.hash p isPublic key) 1 := by
  intro st a ha
  by_cases fit : key.length≤p.maxInput
  · cases h : st.table.lookup key with
    | none =>
      rw [hash_fresh _ _ _ _ fit h] at ha
      obtain ⟨_,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
      cases isPublic <;> simp [program,record]
    | some y =>
      rw [hash_hit _ _ _ _ _ fit h] at ha
      obtain rfl := (PMF.mem_support_pure_iff ..).mp ha
      cases isPublic <;> simp [record]
  · simp only [ROM.hash,fit,ite_false,PMF.mem_support_pure_iff] at ha
    subst a;cases isPublic <;> simp [record]

theorem call (p : ROM.Params) (b : Bool) (n : ℕ) (x : Word) : Adds (OAEPMaskingROM.call p b n x) 1 := by
  intro s a h
  obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp h
  exact hash p false _ s y hy

theorem unguard (h z : ℕ) (c : OAEPMaskingROM.Pair) : Adds (OAEPMaskingROM.unpad h z c) 2 :=
  seq (call _ _ _ _) (fun _ => seq (call _ _ _ _) (fun _ => ret _))

theorem unplus (w : Widths) (s : Bool) (x : Word) :
    Adds (if s then saepUnpad w x else unpad w x) 3 := by
  cases s <;> simp only [Bool.false_eq_true,ite_false,ite_true,unpad,saepUnpad]
  · split
    · exact mono (ret _) (by decide)
    · exact seq (call _ _ _ _) (fun _ => seq (call _ _ _ _) (fun _ => seq (call _ _ _ _) (fun _ => ret _)))
  · split
    · exact mono (ret _) (by decide)
    · exact mono (seq (call _ _ _ _) (fun _ => seq (call _ _ _ _) (fun _ => ret _))) (by decide)

theorem guard_dec (f : Format) (T : Trapdoor) (pk sk c : Word) : Adds (decrypt f T pk sk c) 3 := by
  unfold decrypt
  apply seq (lift _) (k:=3);intro x
  apply seq (lift _) (k:=3);intro y
  split
  · exact mono (ret _) (by decide)
  split
  · exact mono (ret _) (by decide)
  · exact mono (seq (unguard _ _ _) (fun _ => ret _)) (by decide)

theorem plus_dec (w : Widths) (T : Trapdoor) (pk sk c : Word) : Adds (do
    let x ← StateT.lift (TDF.invert T.t T.impl sk c)
    let y ← StateT.lift (TDF.eval T.t T.impl pk x)
    if y=c then unpad w x else pure none) 3 := by
  apply seq (lift _) (k:=3);intro x
  apply seq (lift _) (k:=3);intro y
  split
  · exact unplus w false x
  · exact mono (ret _) (by decide)

theorem rsa_dec (w : Widths) (n d : ℕ) (c : Word) : Adds (SAEPPlusRSA.dec w n d c) 3 := by
  unfold SAEPPlusRSA.dec
  split
  · exact mono (ret _) (by decide)
  dsimp only;split
  · exact mono (ret _) (by decide)
  · exact unplus w true _

end Foundations.OAEPTableGrowth
