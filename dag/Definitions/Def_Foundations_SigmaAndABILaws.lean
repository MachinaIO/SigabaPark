import Definitions.Def_Foundations_SigmaAndABI

/-! # Routing laws for the standard AND ABI
A call through the five-algorithm implementation distributes every paired
field and preserves each shared challenge. The branch algorithms receive the
canonical ABI tuple with their own original parameter headers. -/
namespace Foundations.SigmaAndABI
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ShamirRoot RSAHashWires RSAHashStages SigmaShares
inductive Cell where
  | shared (w : W)
  | paired (l r : W)
def Cell.layout : Cell → Field
  | .shared w => .shared w.length
  | .paired l r => .paired l.length r.length
def Cell.encode : Cell → W
  | .shared w => w
  | .paired l r => encodeTuple [l,r]
def Cell.side (left : Bool) : Cell → W
  | .shared w => w
  | .paired l r => if left then l else r
theorem Cell.length (z : Cell) : z.encode.length=z.layout.size := by
  cases z with
  | shared w => rfl
  | paired l r => exact SigmaORView.len_report (l,r)

def branchInput (header : W) (left : Bool) (cs : List Cell) := encodeTuple (header::cs.map (Cell.side left))
theorem project (pw header : W) (left : Bool) (cs : List Cell) :
    let ws := pw::cs.map Cell.encode
    eval id (encodeTuple ws) ws (params header left (cs.map Cell.layout))=branchInput header left cs := by
  let ws := pw::cs.map Cell.encode
  have e : (cs.zipIdx.map (fun zi => eval id (encodeTuple ws) ws
      (zi.1.layout.read left (zi.2+1))))=cs.map (Cell.side left) := by
    calc _ = cs.zipIdx.map (fun zi => zi.1.side left) := by
               apply List.map_congr_left
               rintro ⟨z,i⟩ hz
               have get := List.mem_zipIdx_iff_getElem?.mp hz
               have h : ws[i+1]?.getD []=z.encode := by simp [ws,List.getElem?_map,get]
               cases z with
               | shared w => exact h
               | paired l r =>
                 cases left
                 · exact secondField_eval ws (i+1) l r h
                 · exact firstField_eval ws (i+1) l r h
         _ = _ := by simpa only [List.map_map,Function.comp_def] using congrArg (List.map (Cell.side left)) (List.zipIdx_map_fst 0 cs)
  simp only [params,eval_tuple,List.map_cons,eval,List.map_id_fun,id_eq,List.zipIdx_map,List.map_map,Function.comp_def,Prod.map_apply]
  exact congrArg (fun a => encodeTuple (header::a)) e

theorem enter (A B : Interface) (pw : W) (h : ℕ) (alg : SigmaProtocol.Alg) (cs : List Cell)
    (valid : cs.map Cell.layout=spec A B h alg) :
    ((implementation A B pw.length h).machine alg).run (encodeTuple (pw::cs.map Cell.encode))=
    (finish A B h alg).M.run (encodeTuple [branchInput A.header true cs,branchInput B.header false cs]) := by
  let ws := pw::cs.map Cell.encode
  have len : ws.map List.length=pw.length::(spec A B h alg).map Field.size := by
    rw [←valid];simp [ws,List.map_map,Function.comp_def,Cell.length]
  have rt := route_run _ (both A B (spec A B h alg)) ws len
  have wiring : eval id (encodeTuple ws) ws (both A B (spec A B h alg))=
      encodeTuple [branchInput A.header true cs,branchInput B.header false cs] := by
    rw [←valid]
    simp only [both,eval_tuple,List.map_cons,List.map_nil,ws,project]
  rw [wiring] at rt
  exact followed _ _ _ _ rt

theorem local_length (header : W) (left : Bool) (cs : List Cell) :
    (branchInput header left cs).length=inputLen header left (cs.map Cell.layout) := by
  rw [branchInput,enc_len,inputLen]
  congr 2
  simp only [List.map_cons,List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro c _
  cases c <;> cases left <;> rfl

theorem wrapped (a b : W) :
    (route [2*a.length+1,2*b.length+1] (wrap a.length b.length)).M.run
      (encodeTuple [encodeTuple [a],encodeTuple [b]])=PMF.pure (encodeTuple [encodeTuple [a,b]]) := by
  have rt := route_run [2*a.length+1,2*b.length+1] (wrap a.length b.length)
    [encodeTuple [a],encodeTuple [b]] (by simp [encodeTuple_cons,encodeTuple_nil])
  have scalar (v : W) : payload false v.length (Turing.MultiTapeTM.frame v)=v := by simpa using payload_frame v []
  simpa [wrap,eval,encodeTuple_cons,encodeTuple_nil,scalar] using rt
end Foundations.SigmaAndABI
