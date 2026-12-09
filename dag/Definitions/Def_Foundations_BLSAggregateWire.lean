import Definitions.Def_Foundations_BLSAggregateUnmask

/-! # Public curve operations for adaptive aggregate extraction

Each row contains the submitted public key and possession proof together with
the simulator's private marks and masks. No key or proof exponent is an input
to the algorithm. Repeated rows contribute separately to the correction. -/
namespace Foundations.BLSAggregateWire
open SigabaNeo Cslib ROM Pairing BLSGroupROM BLSArithmetic BLSAggregateExtraction BLSAggregateUnmask
variable (P : Certified.Params)
local instance prime : Fact P.val.q.Prime := ⟨(Params.primes_of_check P.property.1).2⟩
abbrev F := ZMod P.val.q

structure Wire (P : Certified.Params) where
  honest : Bool
  marked : Bool
  key : Word
  mask : F P
  popMask : F P
  proof : Word

def encode (r : Row P.val.q) : Wire P :=
  ⟨r.honest,r.marked,P.val.g2 r.key.val,r.mask,r.popMask,P.val.g1 r.proof.val⟩

def group (x : F P) := P.val.g1 x.val

theorem canonical (n : ℕ) : P.val.g1 n = group P (n : F P) := by
  apply (CurveOrder.encoded_eq P.val.curve (valid P) _ _).mpr
  change n % P.val.q = ((n : ZMod P.val.q).val % P.val.q)
  rw [ZMod.val_natCast,Nat.mod_mod]

noncomputable def linearCall (c : F P) (base acc : Word) :=
  (CurveScalar.machine P.val.curve P.val.q.log2).M.run (registers P c.val base acc)

theorem linearLaw (c x y : F P) :
    linearCall P c (group P x) (group P y) = PMF.pure (group P (y+c*x)) := by
  rw [linearCall,group,group,linear P _ _ _ ((ZMod.val_lt _).trans Nat.lt_log2_self),canonical P]
  simp

noncomputable def row (T : Transfer P) (pop : Bool) (w : Wire P) (acc : Word) : PMF Word := do
  let base ← T.machine.run w.key
  if pop && !w.honest && w.marked then
    let partialSum ← linearCall P (w.mask-w.popMask) base acc
    linearCall P 1 w.proof partialSum
  else linearCall P w.mask base acc

theorem row_law (T : Transfer P) (pop : Bool) (r : Row P.val.q) (y : F P) :
    row P T pop (encode P r) (group P y) = PMF.pure (group P (y+known pop r)) := by
  have ht := T.run (⟨r.key.val,ZMod.val_lt _⟩ : Scalar P)
  change T.machine.run (P.val.g2 r.key.val) = PMF.pure (group P r.key) at ht
  simp only [row,encode,ht,Probability.PMF.monad_bind_eq_bind,PMF.pure_bind]
  by_cases h : (pop && !r.honest && r.marked) = true
  · simp only [h,ite_true,linearLaw,PMF.pure_bind]
    change linearCall P 1 (group P r.proof) _ = _
    rw [linearLaw]
    simp only [known,h,ite_true]
    congr 2
    ring
  · simp [h,linearLaw,known,mul_comm r.mask r.key]

noncomputable def correction (T : Transfer P) (pop : Bool) (ws : List (Wire P)) (acc : Word) :=
  ws.foldlM (fun s w => row P T pop w s) acc

theorem correction_law (T : Transfer P) (pop : Bool) (rs : List (Row P.val.q)) (y : F P) :
    correction P T pop (rs.map (encode P)) (group P y) =
      PMF.pure (group P (y+(rs.map (known pop)).sum)) := by
  induction rs generalizing y with
  | nil => simp [correction,List.foldlM]
  | cons r rs ih =>
    simp only [correction,List.map_cons,List.foldlM_cons,Probability.PMF.monad_bind_eq_bind,
      row_law,PMF.pure_bind,List.sum_cons]
    exact (ih _).trans (by rw [add_assoc])

noncomputable def extractWire (T : Transfer P) (pop : Bool) (ws : List (Wire P)) (sig : Word) := do
  let s ← correction P T pop ws (group P 0)
  BLSAggregateUnmask.recover P (ws.filter (fun w : Wire P => w.honest && w.marked)).length sig s

theorem extract_law (T : Transfer P) (pop : Bool) (rs : List (Row P.val.q)) (a b : F P)
    (h : ∀ r ∈ rs, Valid a b pop r) (hm : ∃ r ∈ rs, selected r = true) (hs : rs.length<P.val.q) :
    extractWire P T pop (rs.map (encode P)) (group P (rs.map (term b pop)).sum) =
      PMF.pure (group P (a*b)) := by
  obtain ⟨r,hr,hm⟩ := hm
  have hd := List.length_pos_of_mem (List.mem_filter.mpr ⟨hr,hm⟩)
  have count : ((rs.map (encode P)).filter (fun w => w.honest && w.marked)).length =
      (rs.filter selected).length := by rw [List.filter_map]; simp only [List.length_map]; rfl
  simp only [extractWire,Probability.PMF.monad_bind_eq_bind,correction_law,PMF.pure_bind,zero_add,count]
  have eqn := split_sum a b pop rs h
  have out := recovered P _ (rs.map (term b pop)).sum.val (rs.map (known pop)).sum.val a.val b.val hd
    ((List.length_filter_le _ _).trans_lt hs) (by simpa using eqn)
  simpa only [group,ZMod.val_mul] using out

end Foundations.BLSAggregateWire
