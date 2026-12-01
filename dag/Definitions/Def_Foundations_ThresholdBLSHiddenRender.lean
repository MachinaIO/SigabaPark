import Definitions.Def_Foundations_ThresholdBLSHiddenGroupTape

/-! The hidden-group tape releases exactly the shares belonging to the chosen owners. -/
namespace Foundations.ThresholdBLSHiddenRender
open NumberKit SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ThresholdBLSHiddenGroupTape
open ThresholdBLSSelection ThresholdBLSGroupReply ThresholdBLSLinear
abbrev Item := Bool × W
def block (xs : List Item) : List Token := xs.map (fun x => some (x.1,MultiTapeTM.frame x.2))++[none]
def tokens (xs : List (List Item)) := xs.flatMap block
def disclosed (x : Item) : W := if x.1 then [] else x.2

theorem block_laws (ys : List Item) :
    tag (block ys)=List.replicate ys.length true++[false] ∧ mask (block ys)=ys.map Prod.fst ∧
    payload (block ys)=encodeTuple (ys.map Prod.snd) ∧
    output (block ys)=MultiTapeTM.frame (encodeTuple (ys.map disclosed)) := by
  induction ys with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons y ys ih =>
    rcases ih with ⟨a,b,c,d⟩
    obtain ⟨f,x⟩ := y
    change (true::tag (block ys))=_ ∧ (f::mask (block ys))=_ ∧
      MultiTapeTM.frame x++payload (block ys)=_ ∧ frameBody (if f then [false] else MultiTapeTM.frame x)++output (block ys)=_
    rw [a,b,c,d]
    cases f <;> simp [disclosed,List.replicate_succ,encodeTuple_cons,frame_eq,frameBody,List.append_assoc]


theorem roster (xs : List (List Item)) :
    tag (tokens xs)=ThresholdBLSRuntimeGroups.schedule (xs.map List.length) ∧
    mask (tokens xs)=xs.flatten.map Prod.fst ∧ payload (tokens xs)=(xs.map (fun b => encodeTuple (b.map Prod.snd))).flatten ∧
    output (tokens xs)=encodeTuple (xs.map fun b => encodeTuple (b.map disclosed)) := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨a,c,d,e⟩ := block_laws b
    obtain ⟨g,h,j,k⟩ := ih
    change tag (block b++tokens bs)=_ ∧ mask (block b++tokens bs)=_ ∧ payload (block b++tokens bs)=_ ∧ output (block b++tokens bs)=_
    have t : tag (block b++tokens bs)=tag (block b)++tag (tokens bs) := List.map_append
    have m : mask (block b++tokens bs)=mask (block b)++mask (tokens bs) := by simp [mask]
    have p : payload (block b++tokens bs)=payload (block b)++payload (tokens bs) := by simp [payload]
    have o : output (block b++tokens bs)=output (block b)++output (tokens bs) := List.flatMap_append
    rw [t,m,p,o,a,c,d,e,g,h,j,k]
    simp [ThresholdBLSRuntimeGroups.schedule,encodeTuple_cons]


theorem grouped (w owners rows : ℕ) (xs : List (List Item)) (pad : W)
    (width : ∀ b∈xs,∀ x∈b,(MultiTapeTM.frame x.2).length=w)
    (ho : xs.length≤owners) (hr : xs.flatten.length≤rows)
    (hb : ((xs.map (fun b => encodeTuple (b.map Prod.snd))).flatten++pad).length≤rows*w) :
    (machine w owners rows).run (encodeTuple [ThresholdBLSRuntimeGroups.schedule (xs.map List.length),
      (xs.map (fun b => encodeTuple (b.map Prod.snd))).flatten++pad,xs.flatten.map Prod.fst])=
      PMF.pure (encodeTuple (xs.map fun b => encodeTuple (b.map disclosed))) := by
  obtain ⟨a,b,c,d⟩ := roster xs
  rw [←a,←b,←c,←d]
  apply runTape
  · intro flag x hx
    obtain ⟨ys,hy,h⟩ := List.mem_flatMap.mp hx
    have mem : some (flag,x)∈ys.map (fun y : Item => some (y.1,MultiTapeTM.frame y.2)) := by simpa [block,List.mem_append] using h
    obtain ⟨item,hi,e⟩ := List.mem_map.mp mem
    have he := congrArg Prod.snd (Option.some.inj e)
    change MultiTapeTM.frame item.2=x at he
    rw [←he];exact width ys hy item hi
  · have h := congrArg List.length a
    simp only [tag,List.length_map,ThresholdBLSShapePacket.scheduleLength,List.length_flatten] at *
    omega
  · simpa [c] using hb
  · rw [b,List.length_map];exact hr
theorem selected {n R : ℕ} (counts : Fin n → ℕ) (N w : ℕ) (hn : n≤N) (hr : (order counts).length≤R)
    (ys : Fin R → W) (v : Row counts → W) (hide : Row counts → Bool) (hw : ∀ j,(ys j).length=w)
    (live : ∀ j : Fin (order counts).length,ys (Fin.castLE hr j)=v (row counts j)) :
    (machine (2*w+1) N R).run (encodeTuple [ThresholdBLSRuntimeGroups.schedule (List.ofFn counts),
      encodeTuple (List.ofFn ys),(order counts).map hide])=
      PMF.pure (ThresholdBLSSelection.grouped counts (fun j => if hide j then [] else v j)) := by
  let xs := List.ofFn fun i : Fin n => List.ofFn fun j : Fin (counts i) => (hide ⟨i,j⟩,v ⟨i,j⟩)
  have ns : xs.map List.length=List.ofFn counts := by simp [xs,List.map_ofFn,Function.comp_def]
  have bits : xs.flatten.map Prod.fst=(order counts).map hide := by
    simp [xs,order,indices,List.map_flatten,List.map_ofFn,Function.comp_def]
  have view : encodeTuple (xs.map fun b => encodeTuple (b.map disclosed))=ThresholdBLSSelection.grouped counts
      (fun j => if hide j then [] else v j) := by simp [xs,disclosed,ThresholdBLSSelection.grouped,List.map_ofFn,Function.comp_def]
  have len := ThresholdBLSGroupTape.block_len w (List.ofFn ys) (by intro x hx;obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx;exact hw j)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  let pad := encodeTuple (List.ofFn fun j : Fin k => ys (Fin.natAdd (order counts).length j))
  have eq : encodeTuple (List.ofFn ys)=(xs.map (fun b => encodeTuple (b.map Prod.snd))).flatten++pad := by
    rw [List.ofFn_add,ThresholdBLSRosterRender.encoded_append]
    simp only [xs,List.map_ofFn,Function.comp_def]
    have hf := ThresholdBLSGroupReply.flat counts v
    simp only [List.map_ofFn,Function.comp_def] at hf
    rw [←hf]
    exact congrArg (fun f => encodeTuple (List.ofFn f)++pad) (funext live)
  rw [eq,←bits,←ns,←view]
  apply grouped
  · intro b hb x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨l,hl,e⟩ := List.mem_iff_getElem.mp (ThresholdBLSGroupedKernel.member counts ⟨i,j⟩)
    have h := live ⟨l,hl⟩
    rw [show row counts ⟨l,hl⟩=⟨i,j⟩ from e] at h
    simp [←h,hw]
  · simpa [xs] using hn
  · simpa only [List.length_flatten,ns,←length_order] using hr
  · rw [←eq];simpa using len.le
end Foundations.ThresholdBLSHiddenRender
