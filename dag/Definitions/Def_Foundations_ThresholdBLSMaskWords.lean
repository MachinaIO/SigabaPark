import Definitions.Def_Foundations_ThresholdBLSMaskTape
import Definitions.Def_Foundations_PrimeShamirTapeSchemes

/-! Convert the sampled scalar frames into the fixed-width vector consumed by field and curve tapes. -/
namespace Foundations.ThresholdBLSMaskWords
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing Cslib Pairing ThresholdBLSLinear
open RSAHashWires RSAHashStages ShamirRoot ThresholdBLSMaskTape
variable (P : Certified.Params)
def concat : List Expr → Expr
  | [] => .literal []
  | e::es => .cat e (concat es)
theorem eval_concat (x : W) (ws : List W) (es : List Expr) :
    eval id x ws (concat es)=(es.map (eval id x ws)).flatten := by
  induction es <;> simp_all [concat,eval]

def sizes (d : ℕ) := (header P).length::List.replicate d (2*width P+1)
def extract {d : ℕ} (i : Fin d) := Expr.payload (width P) (.reg (1+i.rev.val))
noncomputable def unpack (d : ℕ) := route (sizes P d) (concat (List.ofFn (fun i : Fin d => extract P i)))

theorem slot_len (x : F P) : (slot P x).length=2*width P+1 := by
  simp [slot,BLSBoundedSampler.word,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.length_frame]

def words {d : ℕ} (v : Fin d → F P) := header P :: (List.ofFn fun i => slot P (v i)).reverse
theorem lens {d : ℕ} (v : Fin d → F P) : (words P v).map List.length=sizes P d := by
  simp [words,sizes,List.map_ofFn,Function.comp_def,slot_len]

theorem read {d : ℕ} (v : Fin d → F P) (i : Fin d) : eval id (encodeTuple (words P v)) (words P v) (extract P i)=
    toBits (width P) (v i).val := by
  let xs := List.ofFn fun i => slot P (v i)
  have index (i : Fin d) : xs.reverse[i.rev.val]?.getD []=slot P (v i) := by
    have len : i.rev.val<xs.reverse.length := by simpa [xs] using i.rev.isLt
    rw [List.getElem?_eq_getElem len,Option.getD_some,List.getElem_reverse]
    simp [xs,Fin.rev]
    congr 2
    apply Fin.ext
    simp
    omega
  have qr := payload_frame (toBits (width P) (v i).val) []
  simp only [extract,eval,words,Nat.one_add,List.getElem?_cons_succ,id_eq]
  change payload false (width P) (xs.reverse[i.rev.val]?.getD [])=_
  rw [index]
  simpa [slot,BLSBoundedSampler.word,encodeTuple_cons,encodeTuple_nil] using qr

theorem run (d : ℕ) (v : Fin d → F P) : (unpack P d).M.run (packet P v)=
    PMF.pure (PrimeShamirTapeSchemes.pack (width P) v) := by
  let ws := words P v
  have l := lens P v
  have r := route_run (sizes P d) (concat (List.ofFn (fun i : Fin d => extract P i))) ws l
  change (unpack P d).M.run (encodeTuple ws)=_
  rw [unpack,r,eval_concat,List.map_ofFn]
  simp only [Function.comp_def,ws,read,PrimeShamirTapeSchemes.pack]

noncomputable def sampler (d t : ℕ) := ThresholdBLSMaskTape.machine P t d (unpack P d).M

theorem sample (d t : ℕ) (input : W) : (sampler P d t).run input =
    (ThresholdBLSCoins.vector P t).map (fun v : Fin d → F P => PrimeShamirTapeSchemes.pack (width P) v) := by
  rw [sampler,ThresholdBLSMaskTape.run]
  simp only [run]
  exact PMF.bind_pure_comp ..

end Foundations.ThresholdBLSMaskWords
