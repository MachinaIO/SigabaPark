import Definitions.Def_Foundations_Cascade_PacketKernels
import Definitions.Def_Foundations_Cascade_Final

/-! # Cascade packet costs in the reduction theorem's size measure

The ordinal sampler uses a unary clock cap that is at most twice the
adversary cost. All constants and exponents in the preparation bound are
independent of the adversary, the PRF and the hybrid parameters.
-/
namespace Foundations.Cascade.PublicPacketCost
open SigabaNeo Cslib MerkleBounds NMAC Yao.PrepWriter ShamirRoot PacketRoute

structure Args where
  s : ℕ
  s' : ℕ
  k : ℕ
  n : ℕ
  ell : ℕ
  t1 : ℕ
  f : Impl PRF.sig
  A : Machine 1

def sum (x : Args) := x.s+x.s'+x.k+x.n+x.ell+x.t1+1
def total (x : Args) := sum x*PRF.cost x.f*x.A.cost
def size (x : Args) := total x-1
abbrev P := Poly size
def T (x : Args) := x.A.time
def bits (x : Args) := Nat.log 2 (T x)+1
def I (x : Args) := 2^(bits x)
def params (x : Args) := cp (prfP x.s x.k x.n) x.ell x.s'
def E (x : Args) := ContextTape.bound (params x) (T x) (I x)
def cap (x : Args) := PacketKernels.capacity (params x) (T x) (I x)
noncomputable def pre (x : Args) := PacketKernels.stage (params x) (T x) x.t1 (bits x)

theorem lower (x : Args) : sum x ≤ total x ∧ PRF.cost x.f≤total x ∧ x.A.cost≤total x := by
  have hs : 1≤sum x := by unfold sum;omega
  have hf := one_le_prfCost x.f
  have ha := x.A.one_le_cost
  unfold total
  constructor
  · exact (Nat.le_mul_of_pos_right _ hf).trans (Nat.le_mul_of_pos_right _ ha)
  · exact ⟨(Nat.le_mul_of_pos_left _ hs).trans (Nat.le_mul_of_pos_right _ ha),
      Nat.le_mul_of_pos_left _ (Nat.mul_pos hs hf)⟩

theorem scale (x : Args) : size x+1=total x := by
  have hh := (x.A.one_le_cost).trans (lower x).2.2
  unfold size
  omega

theorem coord {g : Args → ℕ} (h : ∀ x,g x≤sum x) : P g :=
  linear fun x => (h x).trans ((lower x).1.trans_eq (scale x).symm)

theorem ac : P (fun x => x.A.cost) := linear fun x => (lower x).2.2.trans_eq (scale x).symm
theorem tc : P T := ac.of_le (fun x => (show x.A.time≤x.A.cost from Nat.le_add_right ..))
theorem ic : P I := ((MerkleBounds.const 2).mul ac).of_le
  (fun x => (GGM.log_bounds _ x.A.cost x.A.one_le_cost (show x.A.time≤x.A.cost from Nat.le_add_right ..)).2)
theorem bc : P bits := (tc.add (MerkleBounds.const 1)).of_le
  (fun x => Nat.add_le_add_right (Nat.log_le_self ..) _)
theorem kl : P Args.k := coord fun x => by unfold sum;omega
theorem nl : P Args.n := coord fun x => by unfold sum;omega
theorem el : P Args.ell := coord fun x => by unfold sum;omega
theorem tl : P Args.t1 := coord fun x => by unfold sum;omega

theorem saved : P E := by
  unfold E ContextTape.bound NMAC.FreshTable.bound NMAC.FreshTable.entryBound NMAC.PairMachine.tableBound
    NMAC.Separate.wordBound CacheLookup.nodeBound CacheLookup.childBound
  change P (fun x => 2*(x.ell+I x+
    (2*(T x*(2*(2*(x.ell*(2*x.n+1))+2*x.k+6)+1))+2*(T x*(2*(x.ell*(2*x.n+1))+1))+2*T x+3)+
    T x*(2*(2*(x.ell*(2*x.n+1))+2*(T x*(2*(2*x.n+2*x.k+6)+1)+x.k+1)+6)+1))+5)
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact ic | with_reducible exact tc | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem capacity : P cap := by
  have h := saved
  change P (fun x => 2*T x+2*E x+2*x.n+x.k+4)
  repeat' first | with_reducible assumption | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact ic | with_reducible exact tc | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem empty_len (x : Args) : (NMAC.FreshTable.enc (T x) []).length=2*T x+3 := by
  simp [NMAC.FreshTable.enc,PRFMAC.length_three,NMAC.FreshTable.cache,NMAC.FreshTable.tags,
    RedLookup.tableWord,NMAC.PairMachine.table,NMAC.PairMachine.keys,unary,SigabaNeo.Tape.Prog.encodeTuple_nil]

theorem seqP {a b : Args → Stage} (ha : P (fun x => (a x).bound)) (hb : P (fun x => (b x).bound)) :
    P (fun x => (ShamirRoot.seq (a x) (b x)).bound) := ((MerkleBounds.const 500000).mul ha).mul hb

theorem sampleP {g c t : Args → ℕ} (hg : P g) (hc : P c) (ht : P t) :
    P (fun x => (PacketStart.sample (g x) (c x) (t x)).bound) := by
  unfold PacketStart.sample ShamirRoot.seq PacketStart.push ShamirRoot.first Carry.onFirstFactor
  dsimp only
  repeat' first | with_reducible assumption | with_reducible exact capacity | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact ic | with_reducible exact tc | with_reducible exact saved | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem preparer : P (fun x => (pre x).bound) := by
  let m := fun x : Args => cap x+2*x.ell+2*(I x)+2
  have hm : P m := by dsimp [m]; repeat' first | with_reducible assumption | with_reducible exact capacity | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact ic | with_reducible exact tc | with_reducible exact saved | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have hp : P (fun x => (PacketStart.formatter (m x) (T x)).bound) := by
    simp only [PacketStart.formatter,tuple,cat,framed,lit,blank,field,slice,empty_len,List.length_nil]
    repeat' first | with_reducible assumption | with_reducible exact capacity | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact ic | with_reducible exact tc | with_reducible exact saved | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have hpack : P (fun x => (PacketStart.pack (m x) (T x)).bound) := by
    unfold PacketStart.pack route
    dsimp only [List.length_cons,List.length_nil]
    repeat' first | with_reducible assumption | with_reducible exact capacity | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact ic | with_reducible exact tc | with_reducible exact saved | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul
  have hstart : P (fun x => (PacketStart.stage (cap x) (T x) x.ell x.t1 (bits x)).bound) :=
    seqP (sampleP capacity el tl) (seqP (sampleP (by repeat' first | with_reducible assumption | with_reducible exact capacity | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact ic | with_reducible exact tc | with_reducible exact saved | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul) ic bc) hpack)
  apply seqP hstart
  change P (fun x => GGMHM.KM*(cap x+2*(8*(cap x+1)+2)+x.ell*(2*x.n+5)+8*(x.ell+1)+
    3*x.n+5*x.n+x.k+2*(5*cap x+2)+16)^2)
  repeat' first | with_reducible assumption | with_reducible exact capacity | with_reducible exact kl | with_reducible exact nl | with_reducible exact el | with_reducible exact ic | with_reducible exact tc | with_reducible exact saved | with_reducible exact MerkleBounds.const _ | with_reducible apply Poly.pow | with_reducible apply Poly.add | with_reducible apply Poly.mul

theorem preparation_cost : ∃ K D : ℕ,∀ x,(pre x).M.cost≤K*(total x)^D := by
  obtain ⟨K,D,h⟩ := preparer
  exact ⟨K,D,fun x => (pre x).cost.trans (by simpa only [scale] using h x)⟩

end Foundations.Cascade.PublicPacketCost
