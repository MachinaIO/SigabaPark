import Definitions.Def_Foundations_SAEPFrameStack

/-! The short-witness solver on unsigned registers. A subproblem stores its
number of candidate indices. A zero count therefore represents an empty
interval without requiring a signed endpoint. -/
namespace Foundations.SAEPUnsignedDecoder
open SAEPEuclideanStep SAEPShortSolver SAEPNaturalDescent SAEPFrameStack

def frame (n a b k : ℕ) : Frame :=
  if 2*(a%n)≤n then ⟨false,k,n,a%n,b%n⟩
  else ⟨true,k,n,n-a%n,(a*k+b)%n⟩

def orient (f : Frame) (x : ℕ) := if f.flip then f.k-x else x
def back (f : Frame) (j : ℕ) := orient f (ceilLift f.n f.s f.c j)
def count (f : Frame) := (f.s*f.k+f.c)/f.n

theorem fields (n a b k : ℕ) (hn : 0<n) :
    let f := frame n a b k
    (f.s : ℤ)=slope n a ∧ (f.c : ℤ)=offset n a b k ∧ f.n=n ∧ f.k=k ∧
    f.c<n ∧ 2*f.s≤n ∧
    (∀ x : ℕ,x≤k → (orient f x : ℤ)=index n a k x) := by
  have small := Nat.mod_lt a hn
  unfold frame
  split
  · rename_i h
    have hi : 2*((a:ℤ)%n)≤n := by exact_mod_cast h
    simp [slope,offset,index,orient,hi,Nat.mod_lt _ hn,h]
  · rename_i h
    have hi : ¬2*((a:ℤ)%n)≤n := by exact_mod_cast h
    simp [slope,offset,index,orient,hi,Nat.mod_lt _ hn,Int.ofNat_sub small.le]
    constructor
    · omega
    · intro x hx;exact Int.ofNat_sub hx

def go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0,_,_,_,_,_ => none
  | _+1,_,_,_,0,_ => none
  | fuel+1,n,a,b,k+1,w =>
    let f := frame n a b k
    if f.c<w then some (orient f 0) else
    if f.s=0 then none else
    (go fuel f.s (negMod f.s n) (diffMod f.s f.c n) (count f) w).map (back f)

theorem law (fuel n a b M w : ℕ) (hn : 0<n) (cap : n<2^fuel) :
    (go fuel n a b M w).map Int.ofNat=solve fuel n a b ((M:ℤ)-1) w := by
  induction fuel generalizing n a b M with
  | zero => rfl
  | succ fuel ih =>
    cases M with
    | zero => simp [go,solve]
    | succ k =>
      let f := frame n a b k
      obtain ⟨sl,ofst,fnn,fkk,cl,half,idx⟩ := fields n a b k hn
      change (f.s:ℤ)=_ at sl
      change (f.c:ℤ)=_ at ofst
      change 2*f.s≤n at half
      change f.c<n at cl
      change ∀ x : ℕ,x≤k → (orient f x : ℤ)=index n a k x at idx
      simp only [Int.natCast_succ,add_sub_cancel_right,solve,Int.natCast_nonneg,
        not_lt_of_ge,ite_false,←sl,←ofst,go]
      change Option.map Int.ofNat (if f.c<w then some (orient f 0) else if f.s=0 then none else _) = _
      by_cases low : f.c<w
      · have low' : (f.c:ℤ)<w := by exact_mod_cast low
        simp only [low,low',ite_true,Option.map_some,Option.some.injEq]
        exact idx 0 (Nat.zero_le k)
      · have low' : ¬(f.c:ℤ)<w := by exact_mod_cast low
        simp only [low,low',ite_false]
        by_cases zero : f.s=0
        · simp [zero]
        have hs : 0<f.s := Nat.pos_of_ne_zero zero
        have hsi : (0:ℤ)<f.s := by exact_mod_cast hs
        have hni : (0:ℤ)<n := by exact_mod_cast hn
        have sm : f.s<2^fuel := by rw [pow_succ] at cap;omega
        have cnt : (count f:ℤ)=wraps n f.s f.c k := by
          simp [count,wraps,show f.n=n from fnn,show f.k=k from fkk]
        have child := ih f.s (negMod f.s n) (diffMod f.s f.c n) (count f) hs sm
        rw [next fuel n f.s f.c (count f) w hs,cnt] at child
        simp only [zero,ite_false,ne_of_gt hsi]
        rw [←child]
        cases r : go fuel f.s (negMod f.s n) (diffMod f.s f.c n) (count f) w with
        | none => rfl
        | some j =>
          simp only [r,Option.map_some] at child ⊢
          have cert := correct fuel (f.s:ℤ) (-(n:ℤ)) ((f.c:ℤ)-n) (wraps n f.s f.c k-1) w
            hsi (by exact_mod_cast sm)
          rw [←child] at cert
          have lifted := up hni hsi (by exact_mod_cast (show f.s≤n by omega))
            (by exact_mod_cast cl) cert
          have le : ceilLift n f.s f.c j≤k := by
            have hi : lift n f.s f.c (j:ℤ)≤k := lifted.2.1
            rw [lift_law n f.s f.c j hs cl] at hi
            exact_mod_cast hi
          change some ((back f j : ℕ):ℤ) = some (index n a k (lift n f.s f.c (j:ℤ)))
          rw [lift_law n f.s f.c j hs cl]
          exact congrArg some (by simpa only [back,show f.n=n from fnn] using idx _ le)


inductive Phase where
  | down (n a b M : ℕ)
  | ret (v : Option ℕ)

def value : Phase → Option ℕ
  | .down .. => none
  | .ret v => v

def step (w : ℕ) : Phase × List Frame → Phase × List Frame
  | (.ret v,st) => (.ret v,st)
  | (.down _ _ _ 0,st) => (.ret none,st)
  | (.down n a b (k+1),st) =>
    let f := frame n a b k
    if f.c<w then (.ret (some (orient f 0)),st) else
    if f.s=0 then (.ret none,st) else
      (.down f.s (negMod f.s n) (diffMod f.s f.c n) (count f),f::st)

def unroll : Option ℕ × List Frame → Option ℕ × List Frame
  | (v,[]) => (v,[])
  | (v,f::st) => (v.map (back f),st)

theorem descent (w fuel : ℕ) (q : Phase) (st : List Frame) :
    let z := (step w)^[fuel] (q,st)
    z.2.length≤fuel+st.length ∧ z.2.foldl (fun v f => v.map (back f)) (value z.1) =
      st.foldl (fun v f => v.map (back f)) (match q with
        | .ret v => v | .down n a b M => go fuel n a b M w) := by
  induction fuel generalizing q st with
  | zero => cases q <;> simp [value,go]
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases q with
    | ret v =>
      obtain ⟨hl,he⟩ := ih (.ret v) st
      exact ⟨hl.trans (by omega),he⟩
    | down n a b M =>
      cases M with
      | zero =>
        obtain ⟨hl,he⟩ := ih (.ret none) st
        exact ⟨hl.trans (by omega),he⟩
      | succ k =>
        simp only [step,go]
        split
        · obtain ⟨hl,he⟩ := ih (.ret (some (orient (frame n a b k) 0))) st
          exact ⟨hl.trans (by omega),he⟩
        split
        · obtain ⟨hl,he⟩ := ih (.ret none) st
          exact ⟨hl.trans (by omega),he⟩
        · let f := frame n a b k
          obtain ⟨hl,he⟩ := ih (.down f.s (negMod f.s n) (diffMod f.s f.c n) (count f)) (f::st)
          exact ⟨by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hl,he⟩

theorem ascent (fuel : ℕ) (v : Option ℕ) (st : List Frame) (fit : st.length≤fuel) :
    unroll^[fuel] (v,st)=(st.foldl (fun x f => x.map (back f)) v,[]) := by
  induction fuel generalizing st v with
  | zero => cases st <;> simp_all
  | succ fuel ih =>
    rw [Function.iterate_succ_apply]
    cases st with
    | nil => exact ih v [] (by simp)
    | cons f st => exact ih (v.map (back f)) st (by simpa using fit)

def decoder (n a b B : ℕ) :=
  let z := (step B)^[n.size] (.down n a b B,[])
  (unroll^[n.size] (value z.1,z.2)).1

theorem decode_law (n a b B : ℕ) (hn : 0<n) :
    (decoder n a b B).map Int.ofNat=SAEPShortSolver.recover n a b B := by
  obtain ⟨hl,he⟩ := descent B n.size (.down n a b B) []
  dsimp only [decoder]
  rw [ascent _ _ _ (by simpa using hl)]
  change (_ : Option ℕ).map Int.ofNat=_
  rw [he]
  exact law n.size n a b B B hn (Nat.lt_size_self n)

def Fits (W : ℕ) (f : Frame) := f.k<2^W ∧ f.n<2^W ∧ f.s<2^W ∧ f.c<2^W

def FitsPhase (W : ℕ) : Phase → Prop
  | .down n _ _ M => 0<n ∧ n<2^W ∧ M≤2^W
  | .ret _ => True

theorem storage_step (W w : ℕ) (q : Phase) (st : List Frame) (hq : FitsPhase W q)
    (ht : ∀ f∈st,Fits W f) :
    FitsPhase W (step w (q,st)).1 ∧ ∀ f∈(step w (q,st)).2,Fits W f := by
  cases q with
  | ret v => exact ⟨trivial,ht⟩
  | down n a b M =>
    obtain ⟨hn,cap,lim⟩ := hq
    cases M with
    | zero => exact ⟨trivial,ht⟩
    | succ k =>
      let f := frame n a b k
      obtain ⟨_,_,fnn,fkk,cl,half,_⟩ := fields n a b k hn
      change 2*f.s≤n at half
      change f.n=n at fnn
      change f.k=k at fkk
      change f.c<n at cl
      have sl : f.s≤n := by omega
      have cnt : count f≤k := by
        unfold count;rw [show f.n=n from fnn,show f.k=k from fkk]
        apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul hn]
        nlinarith [Nat.mul_le_mul_right k sl]
      by_cases low : f.c<w
      · simpa [step,←show f=frame n a b k from rfl,low,FitsPhase] using ht
      by_cases zero : f.s=0
      · simpa [step,←show f=frame n a b k from rfl,low,zero,FitsPhase] using ht
      simp only [step,←show f=frame n a b k from rfl,low,zero,ite_false,List.mem_cons,FitsPhase]
      refine ⟨⟨Nat.pos_of_ne_zero zero,sl.trans_lt cap,by omega⟩,?_⟩
      intro x hx
      rcases hx with rfl | hx
      · exact ⟨by omega,by omega,sl.trans_lt cap,cl.trans cap⟩
      · exact ht _ hx

theorem storage (W w fuel : ℕ) (q : Phase) (st : List Frame) (hq : FitsPhase W q)
    (ht : ∀ f∈st,Fits W f) :
    let z := (step w)^[fuel] (q,st)
    FitsPhase W z.1 ∧ (∀ f∈z.2,Fits W f) ∧
      (tape W z.2).length≤(fuel+st.length)*(16*W+15) := by
  have inv (i : ℕ) (state : Phase × List Frame)
      (legal : FitsPhase W state.1 ∧ ∀ f∈state.2,Fits W f) :
      FitsPhase W ((step w)^[i] state).1 ∧ ∀ f∈((step w)^[i] state).2,Fits W f := by
    induction i generalizing state with
    | zero => exact legal
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      exact ih _ (storage_step W w state.1 state.2 legal.1 legal.2)
  have ⟨hp,hf⟩ := inv fuel (q,st) ⟨hq,ht⟩
  exact ⟨hp,hf,(stack_size ..).trans_le (Nat.mul_le_mul_right _ (descent w fuel q st).1)⟩
end Foundations.SAEPUnsignedDecoder
