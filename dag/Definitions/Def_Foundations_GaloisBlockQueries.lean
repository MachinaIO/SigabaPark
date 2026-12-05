import CslibFrontier.Foundations.Data.BitString.Binary
import Definitions.Def_Foundations_GaloisAdaptiveDomains
import Definitions.Def_Foundations_PRF
import CslibFrontier.Languages.Probabilistic.QueryCount

/-! Section 9.7. Query the 128-bit primitive on the reserved block, nonce
mask and payload counters and then perform exactly the specified GCM operation.
The address is the 96-bit nonce times 2^32 plus the counter. -/
namespace Foundations.GaloisBlockQueries
open SigabaNeo Cslib GaloisCounter GaloisLengths Probability.PMF
abbrev Bits := BitString 128
abbrev Pgm (α : Type) := OracleComp (fun _ : Bits => Bits) α
def bigEndian (n : ℕ) : Fin (2^n) ≃ BitString n :=
  (BitString.equivFin n).symm.trans (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool))

theorem bigEndian_bit (n : ℕ) (a : Fin (2^n)) (i : Fin n) :
    bigEndian n a i = a.val.testBit (n-1-i.val) := by
  change (BitString.equivFin n).symm a i.rev = _
  rw [BitString.equivFin_symm_apply]
  congr 1
  change n-(i.val+1)=n-1-i.val
  omega

def wire : Addr ≃ Bits := finProdFinEquiv.trans (bigEndian 128)
theorem wire_val (a : Addr) : ((bigEndian 128).symm (wire a)).val = a.1.val*2^32+a.2.val := by
  simp only [wire,Equiv.trans_apply,Equiv.symm_apply_apply]
  change a.2.val+2^32*a.1.val = a.1.val*2^32+a.2.val
  omega

def collect {F α : Type} (repr : Bits ≃ F) : List Addr → ((Addr → F) → α) → (Addr → F) → Pgm α
  | [],done,f => .pure (done f)
  | a::as,done,f => .liftBind (wire a) fun y => collect repr as done (Function.update f a (repr y))

def eval {α : Type} (g : Bits → Bits) : Pgm α → α
  | .pure x => x
  | .liftBind q k => eval g (k (g q))

theorem calls_le {F α : Type} (repr : Bits ≃ F) (as : List Addr) (done : (Addr → F) → α) (f : Addr → F) :
    OracleComp.IsQueryBounded (collect repr as done f) as.length := by
  induction as generalizing f with
  | nil => constructor
  | cons a as ih => exact .liftBind _ _ _ fun y => ih _

def install {F : Type} (as : List Addr) (g f : Addr → F) : Addr → F :=
  fun a => if a ∈ as then g a else f a

theorem collect_eq {F α : Type} (repr : Bits ≃ F) (as : List Addr) (done : (Addr → F) → α)
    (f : Addr → F) (g : Bits → Bits) :
    eval g (collect repr as done f) = done (install as (repr ∘ g ∘ wire) f) := by
  induction as generalizing f with
  | nil => change done f = done (install [] _ f); apply congrArg done; funext z; simp [install]
  | cons a as ih =>
    rw [collect,eval,ih]
    apply congrArg done
    funext z
    by_cases hz : z=a <;> by_cases hs : z∈as <;> simp_all [install,Function.update,Function.comp_def]

variable {F : Type} [Field F] [DecidableEq F]
theorem stream_on (block : Block ≃ F) (f g : Addr → F) (n : Nonce) (k : ℕ)
    (h : ∀ a ∈ payloadCalls n ((k+15)/16), f a=g a) : stream block f n k=stream block g n k := by
  have he := List.map_congr_left (fun a ha => congrArg block.symm (h a ha))
  simp only [stream,he]

theorem on_calls (block : Block ≃ F) (tag : (Length × Length) ↪ F) (n : Nonce) (x : Input)
    (f g : Addr → F) (h : ∀ a ∈ calls n ((x.ct.length+15)/16), f a=g a) :
    encrypt block tag f n x = encrypt block tag g n x ∧
      ∀ t, decrypt block tag f n (x,t) = decrypt block tag g n (x,t) := by
  have hr := h reserved (by simp [calls])
  have hm := h (mask n) (by simp [calls])
  have ht : transform block f n x = transform block g n x := by
    simp only [transform,stream_on block f g n x.ct.length (fun a ha => h a (by simp [calls,ha]))]
  refine ⟨by simp only [encrypt,auth,ht,hr,hm],?_⟩
  intro t
  simp only [decrypt,auth,ht,hr,hm]
  split <;> simp_all

noncomputable def operation (block : Block ≃ F) (tag : (Length × Length) ↪ F) (repr : Bits ≃ F)
    (n : Nonce) (x : Input) :=
  collect repr (calls n ((x.ct.length+15)/16))
    (fun f => (encrypt block tag f n x,fun t => decrypt block tag f n (x,t))) (fun _ => 0)

theorem correct (block : Block ≃ F) (tag : (Length × Length) ↪ F) (repr : Bits ≃ F)
    (n : Nonce) (x : Input) (g : Bits → Bits) :
    OracleComp.IsQueryBounded (operation block tag repr n x) ((x.ct.length+15)/16+2) ∧
    eval g (operation block tag repr n x) =
      (encrypt block tag (repr ∘ g ∘ wire) n x,fun t => decrypt block tag (repr ∘ g ∘ wire) n (x,t)) := by
  unfold operation
  refine ⟨by simpa only [count] using calls_le repr (calls n ((x.ct.length+15)/16)) _ _,?_⟩
  rw [collect_eq]
  have h := on_calls block tag n x (install (calls n ((x.ct.length+15)/16)) (repr ∘ g ∘ wire) (fun _ => 0))
    (repr ∘ g ∘ wire) (fun a ha => by simp [install,ha])
  exact Prod.ext h.1 (funext h.2)

end Foundations.GaloisBlockQueries
