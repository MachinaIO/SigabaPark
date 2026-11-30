import Definitions.Def_Foundations_AEAD
import Definitions.Def_Foundations_MAC
import Definitions.Def_Foundations_GlueP_Bounded
import Definitions.Def_Foundations_Impl_HashSign

/-! The nonce EtM and MAC games group the same four words differently and
keep their histories in opposite orders. The final submission must preserve
freshness even when a nonce or a ciphertext has appeared before. -/
namespace Foundations.AssociatedEtMForge
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog GlueP ElGamalM GGMHM
abbrev W := List Bool
structure Entry where
  c : W
  t : W
  d : W
  nonce : W
  deriving DecidableEq

def cipher (r : Entry) : NonceMAC.Triple := (encodeTuple [r.c,r.t],r.d,r.nonce)
def signed (r : Entry) : NonceMAC.Triple := (encodeTuple [r.c,r.d],r.t,r.nonce)
def word (q : NonceMAC.Triple) := encodeTuple [q.1,q.2.1,q.2.2]

theorem inj_cipher : Function.Injective cipher := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
  obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  have h₄ := encodeTuple_injective h₁
  simp_all

theorem inj_signed : Function.Injective signed := by
  rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ eq
  obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  have h₄ := encodeTuple_injective h₁
  simp_all

theorem fresh (rs : List Entry) (r : Entry) :
    cipher r ∉ rs.map cipher ↔ signed r ∉ rs.reverse.map signed := by
  simp [List.mem_map,inj_cipher.eq_iff,inj_signed.eq_iff]

def program (N : ℕ) : Prog 42 :=
  rdL 0 39 (4*N+3) [1,2,3] ⨾ rdL 1 39 (N+1) [4,5] ⨾
    frmL 6 N [4,2] ⨾ frmL 41 (4*N+2) [6,5,3]
noncomputable def machine (N : ℕ) := boundedM (program N) (12*N+7)
theorem shape (N : ℕ) : (program N).LoopFree ∧ (program N).CoinFree :=
  ⟨⟨lf_rdL ..,lf_rdL ..,lf_frmL ..,lf_frmL ..⟩,
    Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,Bool.and_eq_true_iff.mpr ⟨cf_rdL ..,
      Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩

theorem law (N : ℕ) (r : Entry) (hc : r.c.length ≤ N) (ht : r.t.length ≤ N)
    (hd : r.d.length ≤ N) (hn : r.nonce.length ≤ N) :
    (machine N).run (word (cipher r)) = PMF.pure (word (signed r)) := by
  have hp : (encodeTuple [r.c,r.t]).length ≤ 4*N+2 := by simp [GGM.length_encodeTuple']; omega
  have hl : (word (cipher r)).length ≤ 12*N+7 := by simp [word,cipher,GGM.length_encodeTuple']; omega
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by omega : (word (cipher r)).length ≤ 12*N+7+1)]
  simp only [program,run_seq]
  rw [run_rdL (x := 0) (d := 39) (by decide) _ [1,2,3] [encodeTuple [r.c,r.t],r.d,r.nonce] [] _ rfl
    (by decide) (by decide) (by intro w hw; simp at hw; rcases hw with rfl|rfl|rfl <;> omega)
    (by simp [inputStore,word,cipher]) (by simp [inputStore])]
  rw [run_rdL (x := 1) (d := 39) (by decide) _ [4,5] [r.c,r.t] [] _ rfl
    (by decide) (by decide) (by intro w hw; simp at hw; rcases hw with rfl|rfl <;> omega)
    (by simp [inputStore,updApp]) (by simp [inputStore,updApp])]
  rw [run_frmL_full 6 N [4,2] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [updApp,inputStore,hc,hd])]
  rw [run_frmL_full 41 (4*N+2) [6,5,3] _ (by decide) (by decide) (by
    intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;>
      simp [clrL,updApp,inputStore,GGM.length_encodeTuple'] <;> omega)]
  simp [word,signed,clrL,updApp,inputStore]

def budget (N : ℕ) := (GGMHM.KM+6*3^42*65*241)*(256*(N+1))^2

theorem cost (N : ℕ) : (machine N).cost ≤ budget N := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [program,pcount,pcount_rdL,pcount_frmL]; omega

end Foundations.AssociatedEtMForge
