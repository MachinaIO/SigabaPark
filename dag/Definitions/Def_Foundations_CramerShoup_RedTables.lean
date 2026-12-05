import Definitions.Def_Foundations_CramerShoup_RedChannelBudget
import Definitions.Def_Foundations_CramerShoup_RedService
import Definitions.Def_Foundations_CramerShoup_RedForwardRoutine
import Definitions.Def_Foundations_CramerShoup_RedLocalDecrypt
import Definitions.Def_Foundations_CramerShoup_RedWitnessChannel

/-! # The four concrete reduction machines and their channel-table certificates -/
namespace Foundations.CSM.RedTables
open SigabaNeo Cslib ChannelBudget
open scoped Matrix

noncomputable def normalized (init : Bool) (m : Family) : Family :=
  ⟨fun C t => TotalReturn.wrap C init (m.make C t),TotalReturn.bounded_wrap init m.bounded⟩

noncomputable def lower {ops} : Phase ops → Phase ops
  | .local m cap init => .local (normalized init m) cap init
  | .exchange op m n cap lim init => .exchange op (normalized false m) (normalized init n) cap lim init

def query : Cap := ⟨inspectCap,fun C => by have := inspectCap_le C; unfold nn; omega⟩
def setup : Cap := ⟨Nb,fun C => by unfold nn; omega⟩
def zero : Cap := ⟨fun _ => 0,fun _ => Nat.zero_le _⟩

noncomputable def service {ops} (k : Service.Kind) : Phase ops :=
  .local ⟨fun C _ => Service.body C k,Service.bounded k⟩ zero false

noncomputable def enc {ops} (nested b : Bool) : Phase ops :=
  .local ⟨fun C _ => LocalEncrypt.body C nested b,LocalEncrypt.bounded nested b⟩ query false

noncomputable def dec {ops} (nested : Bool) : Phase ops :=
  .local ⟨fun C _ => LocalDecrypt.body C nested,LocalDecrypt.bounded nested⟩ query false

noncomputable def tracked : Phase 1 :=
  .local ⟨fun C _ => (WitnessChannel.body C false).andThenLin (LocalDecrypt.body C false),
    (WitnessChannel.bounded false).seq (LocalDecrypt.bounded false)⟩ query false

noncomputable def forwardEnc : Phase 2 :=
  .exchange 0 ⟨fun C _ => ForwardEnc.prepare C true,ForwardEnc.bounded true⟩
    ⟨fun C _ => PacketCode.machine C ReturnEnc.code,ReturnEnc.bounded⟩ query Te false

noncomputable def forwardDec : Phase 2 :=
  .exchange 1 ⟨fun C _ => (DecPlan.plan C true).andThenLin (PacketCode.machine C DecFinish.external),
    (DecPlan.bounded true).seq DecFinish.bounded_external⟩
    ⟨fun C _ => PacketCode.machine C (DecFinish.finish false),DecFinish.bounded_finish false⟩ query Sz false

noncomputable def ddh (b : Bool) : Fin 4 → Phase 0 :=
  ![enc false b,dec false,service .view,.local ⟨Ready.ddh,Ready.bounded_ddh⟩ setup true]

noncomputable def kdf (b : Bool) : Fin 4 → Phase 0 :=
  ![enc true b,dec true,service .view,.local ⟨Ready.kdf,Ready.bounded_kdf⟩ setup true]

noncomputable def ae : Fin 4 → Phase 2 :=
  ![forwardEnc,forwardDec,service .view,.local ⟨Ready.cipher,Ready.bounded_cipher⟩ zero true]

noncomputable def tcr (b : Bool) : Fin 6 → Phase 1 :=
  ![enc false b,tracked,service .discard,service .witness,service .view,
    .exchange 0 ⟨prepareCommit,bounded_prepareCommit⟩ ⟨fun C _ => Ready.tcr C,Ready.bounded_tcr⟩ zero (fun C => C.pH.keyLen) true]

noncomputable def standardM {ops} (p : Fin 4 → Phase ops) (C : CramerShoup.Comp) (t N : ℕ) (A : Machine 2) :=
  RedInline.machine C N A (routine (lower ∘ p) C t) (clock (lower ∘ p) C t) (nn C) []

noncomputable def ddhM (b : Bool) (C : CramerShoup.Comp) (t : ℕ) (A : Machine 2) := standardM (ddh b) C t (3*C.P.width) A
noncomputable def kdfM (b : Bool) (C : CramerShoup.Comp) (t : ℕ) (A : Machine 2) := standardM (kdf b) C t (redKdfLen C) A
noncomputable def aeM (C : CramerShoup.Comp) (t : ℕ) (A : Machine 2) := standardM ae C t (pwC C).length A
noncomputable def tcrM (b : Bool) (C : CramerShoup.Comp) (t : ℕ) (A : Machine 2) :=
  InlineFwd.fwdMachine (routine (lower ∘ tcr b) C t) (WitnessDriver.driver C A) [] (clock (lower ∘ tcr b) C t) (nn C)

def Cost {ops} (F : CramerShoup.Comp → ℕ → Machine 2 → Machine ops) :=
  ∃ K d : ℕ, ∀ C t A, (F C t A).cost ≤ K*X C t^d*A.cost

theorem ddh_cost (b : Bool) : Cost (ddhM b) := by
  obtain ⟨k,d,h⟩ := standard (lower ∘ ddh b)
  exact ⟨k,d,fun C t A => h C t _ A (by unfold Nb Sz; omega)⟩

theorem kdf_cost (b : Bool) : Cost (kdfM b) := by
  obtain ⟨k,d,h⟩ := standard (lower ∘ kdf b)
  exact ⟨k,d,fun C t A => h C t _ A (redDriver_inputs C 0 (List.replicate C.pK.zLen false) (by simp)).2.2.1⟩

theorem ae_cost : Cost aeM := by
  obtain ⟨k,d,h⟩ := standard (lower ∘ ae)
  exact ⟨k,d,fun C t A => h C t _ A (by unfold Nb Sz; omega)⟩

theorem tcr_cost (b : Bool) : Cost (tcrM b) := witness (lower ∘ tcr b)

def estimate (f : CramerShoup.Comp → ℕ → Machine 2 → ℕ) :=
  ∃ k d : ℕ, ∀ C t A, f C t A ≤ k*X C t^d*A.cost

private theorem merge (f g : CramerShoup.Comp → ℕ → Machine 2 → ℕ) (hf : estimate f) (hg : estimate g) :
    estimate (fun C t A => max (f C t A) (g C t A)) := by
  obtain ⟨k,d,hd⟩ := hf; obtain ⟨m,e,he⟩ := hg
  refine ⟨max k m,max d e,fun C t A => max_le ?_ ?_⟩
  · exact (hd C t A).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left ..)
      (Nat.pow_le_pow_right (one_le_X C t) (le_max_left ..))))
  · exact (he C t A).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_right ..)
      (Nat.pow_le_pow_right (one_le_X C t) (le_max_right ..))))

theorem uniform : ∃ K d : ℕ, ∀ C t (A : Machine 2),
    (∀ b, (ddhM b C t A).cost ≤ K*X C t^d*A.cost) ∧
    (∀ b, (tcrM b C t A).cost ≤ K*X C t^d*A.cost) ∧
    (∀ b, (kdfM b C t A).cost ≤ K*X C t^d*A.cost) ∧
    (aeM C t A).cost ≤ K*X C t^d*A.cost := by
  let f := fun b C t A => (ddhM b C t A).cost
  let g := fun b C t A => (tcrM b C t A).cost
  let h := fun b C t A => (kdfM b C t A).cost
  let j := fun C t A => (aeM C t A).cost
  have a := merge (f false) (f true) (ddh_cost false) (ddh_cost true)
  have c := merge (g false) (g true) (tcr_cost false) (tcr_cost true)
  have e := merge (h false) (h true) (kdf_cost false) (kdf_cost true)
  obtain ⟨K,d,hs⟩ := merge _ _ a (merge _ _ c (merge _ j e ae_cost))
  refine ⟨K,d,fun C t A => ?_⟩
  have hb := hs C t A
  simp only [max_le_iff] at hb
  exact ⟨(fun b => by cases b; exact hb.1.1; exact hb.1.2),
    (fun b => by cases b; exact hb.2.1.1; exact hb.2.1.2),
    (fun b => by cases b; exact hb.2.2.1.1; exact hb.2.2.1.2),hb.2.2.2⟩

end Foundations.CSM.RedTables
