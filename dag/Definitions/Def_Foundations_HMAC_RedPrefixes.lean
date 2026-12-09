import Definitions.Def_Foundations_HMAC_RedInput
import Definitions.Def_Foundations_QFetchU
import Definitions.Def_Foundations_GlueP

/-! The key-derivation adversary extracts the raw challenge. The second nest
hybrid queries the IV and prepends an independent uniform inner key. The
continuation in both laws takes a raw concatenated NMAC key as input. -/
namespace Foundations.HMAC.RedPrefixes
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

noncomputable def extract (L : ℕ) : Machine :=
  parseM [1,2] (.prim (.copy 41 2)) (L+1) L

theorem run_extract (pw r : List Bool) (L : ℕ) (h : (encodeTuple [pw,r]).length ≤ L) :
    (extract L).run (encodeTuple [pw,r]) = PMF.pure r := by
  have h' := h
  rw [PRFMAC.length_two] at h'
  rw [extract,run_parseM [1,2] (by unfold Reserved; decide) (.prim (.copy 41 2)) trivial rfl _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro a (rfl|rfl) <;> omega) h]
  rfl

theorem cost_extract (L : ℕ) : (extract L).cost ≤ KM*(L+2*(8*(L+1)+2)+3)^2 :=
  cost_parseM_le (Q := .prim (.copy 41 2)) [1,2] trivial _ _

def kdLength (s : Setting) (g : ℕ) :=
  2*(PRG.paramsWord (kdParams s g)).length+4*s.chainLen+2

noncomputable def kd (s : Setting) (g : ℕ) (M : Machine) :=
  (extract (kdLength s g)).andThenLin M

theorem kd_law (s : Setting) (g : ℕ) (pw : List Bool) (hf : List Bool → List Bool → List Bool)
    (A : Machine 1) (M : Machine)
    (h : ∀ r : List Bool, r.length = s.chainLen+s.chainLen → M.run r = keyGame s pw hf A r) :
    KdRed s g pw hf A (kd s g M) := by
  intro r hr
  rw [kd, Machine.run_andThenLin,PRG.challengeWord,run_extract _ _ _ (by
    rw [PRFMAC.length_two,hr]; unfold kdLength; omega),PMF.pure_bind,h r hr]

theorem kd_cost (s : Setting) (g : ℕ) (M : Machine) :
    let L := kdLength s g
    (kd s g M).cost ≤ 500000*(KM*(L+2*(8*(L+1)+2)+3)^2)*M.cost :=
  (Machine.cost_andThenLin_le_mul _ _).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cost_extract _)))

def prefixP (n : ℕ) : Prog 42 := coinsL 41 37 n ⨾ mvL 41 0 n
noncomputable def prependM (n : ℕ) : Machine := pM (prefixP n) n

theorem run_prefix (n : ℕ) (v : List Bool) (hv : v.length = n) :
    (prependM n).run v = (uniformWord n).map (fun u => u++v) := by
  rw [prependM,run_pM_law _ (show (prefixP n).LoopFree from ⟨lf_coinsL ..,lf_mvL ..⟩) _ _ hv.le,
    prefixP,law_seq,law_coinsL (by decide) _ _ (by simp [inputStore]),PMF.bind_map,PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  congr 1
  funext u
  simp [law_eq_run_of_coinFree _ (cf_mvL ..),run_mvL (by decide : (41 : Fin 42) ≠ 0),
    inputStore,Function.update_apply,List.take_of_length_le hv.le]

theorem prefix_cost (n : ℕ) : (prependM n).cost ≤ KM*(n+(3*n+1)+(2*n+1)+1)^2 := by
  apply (cost_pM_le _ (show (prefixP n).LoopFree from ⟨lf_coinsL ..,lf_mvL ..⟩) _).trans
  simp [prefixP,pcount,pcount_coinsL,pcount_mvL,Nat.add_assoc]

noncomputable def fetch (s : Setting) (M : Machine) : Machine 1 := QFetchU.machine s.iv s.chainLen M

theorem fetch_law (s : Setting) (hiv : s.iv.length = s.chainLen) (M : Machine)
    (φ : List Bool → List Bool) (hv : (φ s.iv).length = s.chainLen) (x : List Bool) :
    ((fetch s M).runWith (PRF.evalOracle s.chainLen fun a => PMF.pure (φ a)) x ()).map Prod.fst =
      M.run (φ s.iv) := by
  let O := PRF.evalOracle s.chainLen fun a => PMF.pure (φ a)
  have he : O (Fin.last 0,s.iv) () = PMF.pure (φ s.iv,()) := by simp [O,PRF.evalOracle,hiv]
  change ((QFetchU.machine s.iv s.chainLen M).runWith O x ()).map _ = _
  rw [QFetchU.machine_law _ _ _ _ _ (by rw [he]; intro r hr; rw [PMF.mem_support_pure_iff] at hr; simpa [hr] using hv.le),
    he,PMF.pure_bind,LamportR.runWith_closed,PMF.map_comp]
  exact PMF.map_id _

noncomputable def top2 (s : Setting) (M : Machine) := fetch s ((prependM s.chainLen).andThenLin M)

theorem top2_law (s : Setting) (hiv : s.iv.length = s.chainLen) (t : ℕ) (pw : List Bool)
    (hf : List Bool → List Bool → List Bool) (A : Machine 1) (M : Machine)
    (h : ∀ r : List Bool, r.length = s.chainLen+s.chainLen → M.run r = keyGame s pw hf A r) :
    TopRed2 s t pw hf A (top2 s M) := by
  intro φ hv
  rw [top2,fetch_law s hiv _ φ hv,Machine.run_andThenLin,run_prefix _ _ hv,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro u hu
  exact h _ (by rw [List.length_append,hv,BitString.length_of_mem_support_uniformList hu])

theorem top2_cost (s : Setting) (M : Machine) : (top2 s M).cost ≤
    QFetchU.factor 0 s.iv.length s.chainLen *
    (500000*(KM*(s.chainLen+(3*s.chainLen+1)+(2*s.chainLen+1)+1)^2)*M.cost) :=
  (QFetchU.machine_cost ..).trans (Nat.mul_le_mul_left _
    ((Machine.cost_andThenLin_le_mul _ _).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (prefix_cost _)))))

end Foundations.HMAC.RedPrefixes
