import Definitions.Def_Foundations_IBEClockedTape
import Definitions.Def_Foundations_GQCost
import Definitions.Def_Foundations_ROMKDFHashHandler
/-! # Deterministic shared-table stage for an IBE presampled digest
The third input register holds the reserved output for this physical query.
The old table is retained on repeated names, including empty digests. -/
namespace Foundations.IBESeededCache
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM GlueP GGMHM
open ROMKDF ROMKDF.CacheEncoding ROMKDF.CacheReply ROMKDF.HashHandler
def core (h : ROM.Params) (N L : ℕ) : Prog 42 :=
  .prim (.copy 38 36) ⨾ .prim (.clear 36) ⨾ body h N L
noncomputable def machine (h : ROM.Params) (N L : ℕ) :=
  parseM [10,1,36] (core h N L) (room h N L) (room h N L)
private theorem ready (x cache v : Word) :
    Prim.apply (.clear (36 : Fin 42)) (Prim.apply (.copy 38 36) (ld [10,1,36] [x,cache,v])) =
      Function.update (ld [10,1] [x,cache]) 38 v := by
  funext i
  by_cases h : i=36
  · subst i; rfl
  by_cases g : i=38
  · subst i; rfl
  simp [Prim.apply,ld,updApp,Function.update_apply,h,g]
theorem run (h : ROM.Params) (N L : ℕ) (x v : Word) (s : ROM.State) (hx : x.length≤L+1)
    (hv : v.length=h.outLen) (ok : BoundedHost.Good h N L s) (active : s.publicLog.length<N) :
    (machine h N L).run (encodeTuple [x,enc N s,v]) =
      PMF.pure (let r := IBEClockedTape.read h v true x s;encodeTuple [r.1,enc N r.2]) := by
  have cs := size h N L s ok
  have lf : (core h N L).LoopFree := ⟨trivial,trivial,lf_body ..⟩
  have cf : (core h N L).CoinFree := EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl (cf_body ..))
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ lf cf _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false];rintro z (rfl|rfl|rfl) <;> unfold room <;> omega)
    (by rw [PRFMAC.length_three];unfold room;omega),core,run_seq,run_prim,run_seq,run_prim,ready,run_body h N L x v s hx hv ok]
  simp only [result,active,ite_true,IBEClockedTape.read]
  by_cases legal : x.length≤h.maxInput
  · simp only [legal,ite_true];cases s.table.lookup x <;> rfl
  · simp only [legal,ite_false]
theorem uniform : ∃ C e : ℕ, ∀ h N L,(machine h N L).cost≤C*(h.maxInput+h.outLen+N+L+1)^e := by
  let B (h : ROM.Params) N L := room h N L
  have budget (h : ROM.Params) (N L : ℕ) :
      (body h N L).pcount ≤ 300*(B h N L+1)+h.maxInput+N*(32*entryCap h+25)+80 := by
    have ce (f : Bool) (r : Fin 42) : pcount (emit (B h N L) f r) ≤ 71*(B h N L+1) := by
      have hs := ROMKDF.CacheWrite.count_set (B h N L) f
      have hf := ROMKDF.CacheWrite.count_finish (B h N L)
      simp [emit,pcount];omega
    have a := ce true 38; have b := ce false 20; have c := ce false 30
    change pcount (Front.front (B h N L) ⨾ _ ⨾ _ ⨾ _ ⨾ after (B h N L)) ≤ _
    simp only [Front.front,NMAC.FreshTable.front,pcount,after,choose,pcount_rdL,pcount_dropL,pcount_scanL,pcount_frmL,List.length_cons,List.length_nil]
    omega
  let Z (x : ROM.Params × ℕ × ℕ) := x.1.maxInput+x.1.outLen+x.2.1+x.2.2
  have hi : MerkleBounds.Poly Z (fun x => x.1.maxInput) := MerkleBounds.linear (by intro x;dsimp [Z];omega)
  have ho : MerkleBounds.Poly Z (fun x => x.1.outLen) := MerkleBounds.linear (by intro x;dsimp [Z];omega)
  have hn : MerkleBounds.Poly Z (fun x => x.2.1) := MerkleBounds.linear (by intro x;dsimp [Z];omega)
  have hl : MerkleBounds.Poly Z (fun x => x.2.2) := MerkleBounds.linear (by intro x;dsimp [Z];omega)
  have upper : MerkleBounds.Poly Z (fun x => (machine x.1 x.2.1 x.2.2).cost) := by
    apply MerkleBounds.Poly.of_le (g:=fun x : ROM.Params × ℕ × ℕ => KM * (room x.1 x.2.1 x.2.2 + 3*(8*room x.1 x.2.1 x.2.2+2)+
      (300*(room x.1 x.2.1 x.2.2+1)+x.1.maxInput+x.2.1*(32*entryCap x.1+25)+80)+10)^2)
    · unfold room storeCap entryCap
      with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow
    · rintro ⟨h,N,L⟩
      apply (cost_parseM_le _ (show (core h N L).LoopFree from ⟨trivial,trivial,lf_body ..⟩) _ _).trans
      apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
      have bound := budget h N L
      change _ + 3*(8*_+2) + ((core h N L).pcount) + 2 ≤ _
      simp only [core,pcount]
      dsimp only [B] at bound
      omega
  obtain ⟨C,e,h⟩ := upper
  exact ⟨C,e,fun p N L => h ⟨p,N,L⟩⟩
end Foundations.IBESeededCache
