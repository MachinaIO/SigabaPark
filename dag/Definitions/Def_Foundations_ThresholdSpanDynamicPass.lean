import Definitions.Def_Foundations_ThresholdSpanPivotWriter
import Definitions.Def_Foundations_ThresholdSpanPackedRows
import Definitions.Def_Foundations_ThresholdSpanPaddedRounds

/-! One physical arithmetic batch for a matrix whose pivot column is discovered
at runtime. A zero coefficient row is assigned denominator one and multiplier
zero, and therefore copies every augmented entry. -/
namespace Foundations.ThresholdSpanDynamicPass
open SigabaNeo SigabaNeo.Lattices.Algo Cslib CurveField GlueP Yao.PrepWriter Cascade.PacketRoute ShamirRoot
open ThresholdSpanEliminate ThresholdSpanMatrixPass ThresholdSpanPivotTape
open PrimeShamirTapeSchemes (pack)
open ThresholdSpanPackedRows (aug)
variable {q m n : ℕ} [Fact q.Prime]
abbrev Z (m n : ℕ) := Fin (m*(n+1))
def datum (w : ℕ) (reg : Fin 40) {s : ℕ} (j : Fin s) := slice reg (j.val*w) w
def request (q : ℕ) (j : Option (Fin n)) (z : Z m n) :=
  let w := W q
  let v := j.elim (lit (word q 1)) (fun l => datum w 1 l)
  let a := j.elim (lit (word q 0)) (fun l => datum w 2 (slot (point z).1 l.castSucc))
  tuple [v,a,datum w 3 (point z).2,datum w 2 z]
def queue (q m n : ℕ) (j : Option (Fin n)) :=
  tuple (List.ofFn (request q j : Z m n → Writer))
def width (q m n : ℕ) := RSAHashStages.bytes [W q*n,W q*(m*(n+1)),W q*(n+1)]
noncomputable def prepare (q m n : ℕ) := route (width q m n) [1,2,3]
  (ThresholdSpanPivotWriter.choose (W q) (fun j => queue q m n (some j)) (queue q m n none) (List.finRange n))
noncomputable def machine (q m n : ℕ) := (prepare q m n).M.andThenLin
  (ThresholdSpanPivotBatch.batch q (cap m (n+1) (W q)) (m*(n+1)))
def input (r : Row (ZMod q) n) (rs : Fin m → Row (ZMod q) n) :=
  [pack (W q) r.1,packed (W q) (fun i => aug (rs i)),pack (W q) (aug r)]
def operands (r : Row (ZMod q) n) (rs : Fin m → Row (ZMod q) n) (j : Option (Fin n)) (z : Z m n) :=
  arg (j.elim 1 r.1) (j.elim 0 (rs (point z).1).1) (aug r (point z).2) (aug (rs (point z).1) (point z).2)
theorem prepare_run (r : Row (ZMod q) n) (rs : Fin m → Row (ZMod q) n) :
    (prepare q m n).M.run (encodeTuple (input r rs))=
    PMF.pure (encodeTuple (List.ofFn (operands r rs (pivot r)))) := by
  let fs := input r rs
  let e := env (ld [1,2,3] fs)
  have h1 : e 1=pack (W q) r.1 := by simp (config:={decide:=true}) [e,fs,input,env,ld,port,updApp,Function.update_apply]
  have h2 : e 2=packed (W q) (fun i => aug (rs i)) := by simp (config:={decide:=true}) [e,fs,input,env,ld,port,updApp,Function.update_apply]
  have h3 : e 3=pack (W q) (aug r) := by simp (config:={decide:=true}) [e,fs,input,env,ld,port,updApp,Function.update_apply]
  have piece (j : Option (Fin n)) (z : Z m n) : (request q j z).value e=operands r rs j z := by
    have back (i : Fin m) (l : Fin (n+1)) : point (slot i l)=(i,l) := finProdFinEquiv.symm_apply_apply _
    haveI : Fact (1<q) := ⟨(Fact.out : q.Prime).one_lt⟩
    cases j <;> simp [ZMod.val_one,request,operands,arg,fields,word,AdditivePad.word,datum,value_tuple,slice,lit,h1,h2,h3,packed,
      ThresholdGSFlatVector.slice,back,aug]
  have all (j : Option (Fin n)) : (queue q m n j).value e=encodeTuple (List.ofFn (operands r rs j)) := by
    simp [queue,value_tuple,List.map_ofFn,Function.comp_def,piece]
  have hw : q≤2^(W q) := by have := Nat.lt_size_self q;change q≤2^(q.size+1);rw [pow_succ];omega
  have sel := ThresholdSpanPivotWriter.choose_value (W q) hw r e h1 (fun j => queue q m n (some j)) (queue q m n none) (List.finRange n)
  change _=((pivot r).elim (queue q m n none) (fun j => queue q m n (some j))).value e at sel
  have fits : (encodeTuple fs).length≤width q m n := by simp [fs,input,packed,width,RSAHashStages.enc_len,RSAHashStages.bytes]
  rw [prepare,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl fits]
  apply congrArg PMF.pure
  apply sel.trans
  cases pivot r <;> apply all
theorem run (r : Row (ZMod q) n) (rs : Fin m → Row (ZMod q) n) :
    (machine q m n).run (encodeTuple (input r rs))=PMF.pure (encodeTuple (List.ofFn fun z : Z m n =>
      word q (aug (ThresholdSpanPaddedRounds.eliminate r (rs (point z).1)) (point z).2).val)) := by
  let j := pivot r
  let xs := List.ofFn (operands r rs j)
  let ys := List.ofFn fun z : Z m n => word q (aug (ThresholdSpanPaddedRounds.eliminate r (rs (point z).1)) (point z).2).val
  have one (z : Z m n) : (cell q).M.run (operands r rs j z)=PMF.pure (word q (aug (ThresholdSpanPaddedRounds.eliminate r (rs (point z).1)) (point z).2).val) := by
    cases hp : pivot r with
    | none =>
      simpa [j,hp,operands,ThresholdSpanPaddedRounds.eliminate] using
        (ThresholdSpanPivotTape.run (1 : ZMod q) 0 (aug r (point z).2) (aug (rs (point z).1) (point z).2) one_ne_zero)
    | some l =>
      have nz : r.1 l≠0 := by simpa using List.find?_some hp
      have eq (s : Row (ZMod q) n) (v : Fin (n+1)) :
          aug (reduce r l s) v=aug s v-(s.1 l/r.1 l)*aug r v := by
        cases v using Fin.lastCases <;> simp [aug,reduce]
      simpa [j,hp,operands,ThresholdSpanPaddedRounds.eliminate,eq] using
        (ThresholdSpanPivotTape.run (r.1 l) ((rs (point z).1).1 l) (aug r (point z).2) (aug (rs (point z).1) (point z).2) nz)
  have fit : (encodeTuple xs).length≤cap m (n+1) (W q) := by
    apply GenericThresholdDec.tuple_bound _ _ _ (by simp [xs])
    intro t ht
    obtain ⟨z,rfl⟩ := List.mem_ofFn.mp ht
    simp [operands,arg,fields,word,AdditivePad.word,RSAHashStages.enc_len]
  have hh := GenericThresholdSig.MapTape.applyAll_run (cell q).M (GGMHM.idM ((m*(n+1))*(2*W q+1))) xs _ fit
  have all : xs.map (cell q).M.run=ys.map PMF.pure := by simp [xs,ys,List.map_ofFn,Function.comp_def,one]
  rw [show xs.length=m*(n+1) from List.length_ofFn,all,GenericThresholdDec.seq_pure,PMF.pure_bind] at hh
  rw [machine,Machine.run_andThenLin,prepare_run,PMF.pure_bind]
  apply hh.trans
  apply GGMHM.run_idM
  apply GenericThresholdDec.tuple_bound _ _ _ (by simp [ys])
  intro t ht
  obtain ⟨z,rfl⟩ := List.mem_ofFn.mp ht
  simp [word,AdditivePad.word]
private def slotBound (q m n : ℕ) := (m*(n+1)+(n+1))*(W q)+6*W q+6
private theorem datum_bound (q m n : ℕ) (reg : Fin 40) {s : ℕ} (j : Fin s) (h : s≤m*(n+1)+(n+1)) :
    (datum (W q) reg j).bound≤slotBound q m n := by
  have := Nat.mul_le_mul_right (W q) (j.isLt.le.trans h)
  simp [datum,slice,slotBound];omega
private theorem tuple_bound (ws : List Writer) (B : ℕ) (h : ∀ w∈ws,w.bound≤B) :
    (tuple ws).bound≤ws.length*(2*B+1)+1 := by
  induction ws with
  | nil => simp [tuple,lit]
  | cons a xs ih =>
    have ha := h a (by simp)
    have hx := ih fun a mem => h a (by simp [mem])
    simp only [tuple,cat,framed,List.length_cons,Nat.succ_mul xs.length]
    omega
private def reqBound (q m n : ℕ) := 4*(2*slotBound q m n+1)+1
private theorem request_bound (q m n : ℕ) (j : Option (Fin n)) (z : Z m n) :
    (request q j z).bound≤reqBound q m n := by
  apply tuple_bound _ (slotBound q m n)
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · cases j with
    | none => simp [lit,word,AdditivePad.word,slotBound,W];omega
    | some l => apply datum_bound;omega
  · cases j with
    | none => simp [lit,word,AdditivePad.word,slotBound,W];omega
    | some l => apply datum_bound;omega
  · apply datum_bound;omega
  · apply datum_bound;omega
private def queueBound (q m n : ℕ) := m*(n+1)*(2*reqBound q m n+1)+1
private theorem queue_bound (q m n : ℕ) (j : Option (Fin n)) :
    (queue q m n j).bound≤queueBound q m n := by
  simpa only [queue,queueBound,List.length_ofFn] using tuple_bound (List.ofFn (request q j : Z m n → Writer))
    (reqBound q m n) (fun w mem => by obtain ⟨z,rfl⟩ := List.mem_ofFn.mp mem;exact request_bound ..)
structure Params where
  q : ℕ
  m : ℕ
  n : ℕ
def size (s : Params) := W s.q+s.m+s.n
theorem uniform : ∃ K e : ℕ,∀ s : Params,(machine s.q s.m s.n).cost≤K*(size s+1)^e := by
  change MerkleBounds.Poly size _
  have w : MerkleBounds.Poly size (fun s => W s.q) := MerkleBounds.linear (by intro s;unfold size;omega)
  have m : MerkleBounds.Poly size Params.m := MerkleBounds.linear (by intro s;unfold size;omega)
  have n : MerkleBounds.Poly size Params.n := MerkleBounds.linear (by intro s;unfold size;omega)
  have qb : MerkleBounds.Poly size (fun s => queueBound s.q s.m s.n) := by
    unfold queueBound reqBound slotBound
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul
  have chosen := (qb.add ((n.mul w).mul (((n.mul w).add qb).add (MerkleBounds.const 5)))).of_le (fun s => by
    apply (ThresholdSpanPivotWriter.choose_bound (W s.q) (queueBound s.q s.m s.n)
      (fun j => queue s.q s.m s.n (some j)) (queue s.q s.m s.n none) (fun j => queue_bound ..) (List.finRange s.n)).trans
    simp only [List.length_finRange]
    exact Nat.add_le_add_right (queue_bound ..) _)
  have prep : MerkleBounds.Poly size (fun s => (prepare s.q s.m s.n).bound) := by
    simp only [prepare,route,width,RSAHashStages.bytes,List.length_cons,List.length_nil,List.sum_cons,List.sum_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul | apply MerkleBounds.Poly.pow
  have room : MerkleBounds.Poly size (fun s => cap s.m (s.n+1) (W s.q)) := by
    simp only [cap,RSAHashStages.bytes,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply MerkleBounds.Poly.add | apply MerkleBounds.Poly.mul
  obtain ⟨A,d,h⟩ := ThresholdSpanPivotCost.uniform
  exact GenericThresholdSig.KeyGenTape.seqCost (prep.of_le fun _ => Stage.cost _) (((MerkleBounds.const A).mul
    ((((w.add room).add (m.mul (n.add (MerkleBounds.const 1)))).add (MerkleBounds.const 1)).pow d)).of_le
      (fun i => h i.q (cap i.m (i.n+1) (W i.q)) (i.m*(i.n+1))))
end Foundations.ThresholdSpanDynamicPass
