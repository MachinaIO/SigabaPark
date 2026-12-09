import Definitions.Def_Foundations_ThresholdCCAOpenAssembly

/-! # Invariant and capacities for all reachable threshold CCA sessions -/
namespace Foundations.ThresholdCCAPorts.Data
open SigabaNeo SigabaNeo.Tape.Prog Cslib GenericThresholdDecC Threshold GGMHM
open GenericThresholdSig (Word Key)
open ThresholdCCASession (Session encode)
variable (D : ThresholdCCAPorts.Data)

def pub := D.before.length+(2*D.T+1)+D.afterKey.length
def journalWidth := D.K*(2*(2*D.T+6)+1)
def stateWidth := 2*D.pub+2*D.T+3+D.journalWidth
def keyWidth := 2*D.p.n+2*PKE.cost D.cipher+2
noncomputable def openWidth := D.p.n*(2*((implementation D.p D.b D.sharing D.cipher).machine ThresholdDec.Alg.dec).time+1)
noncomputable def width := ThresholdCCAChallengeWidth.capacity D.p.n D.k (PKE.cost D.cipher) (PKE.paramsWord D.b).length
  D.pub D.T D.T D.stateWidth
noncomputable def allocation := 2+D.T+D.stateWidth+D.width+D.openWidth+(SecretSharing.paramsWord GenericThresholdDec.words (GenericThresholdDec.sp D.p)).length+
  (PKE.cost D.cipher+1)+D.p.n*(2*D.keyWidth+1)+(2*(ThresholdDec.paramsWord D.p).length+2*D.keyWidth+2)
def replyWidth := 6*D.B+3+D.p.n*(2*D.B+1)+1

structure Valid (s : Session) : Prop where
  canonical : ∃ ks : List Word,ks.length=D.p.n ∧ encodeTuple ks=s.1
  publicBound : s.1.length≤D.pub
  count : s.2.2.length≤D.K
  entries : ∀ z∈s.2.2,z.2.length≤D.T
  phase : match s.2.1 with
    | .active L => IsIndexSet D.p.n (D.p.t-1) L ∧ (encFinset L).length≤D.T
    | _ => s.2.2=[]

structure Fits : Prop where
  enough : D.allocation≤D.B
  slots : List.finRange D.p.n=D.left++D.j::D.right
  notLeft : D.j∉D.left
  notRight : D.j∉D.right
  index : D.left.length=D.j.val
  keys : ∀ i∈D.left++D.right,∃ z : Key,z∈(PKE.keyGen D.b D.cipher).support ∧ z.2=D.secret i
  prefixes : ∃ a b : List Word, D.before=encodeTuple a ∧ D.afterKey=encodeTuple b ∧ a.length+1+b.length=D.p.n

theorem state_bound (s : Session) (v : D.Valid s) : (encode s).length≤D.stateWidth := by
  obtain ⟨pk,phase,log⟩ := s
  have pub := v.publicBound
  have h := ThresholdCCAReplay.width log D.K D.T v.count v.entries
  cases phase with
  | fresh => simp [encode,ThresholdSetupPacket.fresh,stateWidth];change pk.length≤D.pub at pub;omega
  | aborted => simp [encode]
  | active L =>
    have e : (encFinset L).length≤D.T := v.phase.2
    change pk.length≤D.pub at pub
    simp [encode,ThresholdCCAIngress.live,stateWidth,journalWidth,GGM.length_encodeTuple'];omega

theorem initial_valid (f : D.Fits) (q : Word) (hq : q.length≤D.T) : D.Valid (D.initial q) := by
  obtain ⟨a,b,ha,hb,len⟩ := f.prefixes
  have field := (ThresholdCCASessionInit.width q).trans hq
  refine ⟨⟨a++ThresholdCCASessionInit.field q::b,by simp;omega,?_⟩,?_,by simp [initial],by simp [initial],rfl⟩
  · simp only [initial,pk,ha,hb,ThresholdCCASessionInit.valid]
  · simp only [initial,pk,ThresholdCCASessionInit.embedded,List.length_append,Turing.MultiTapeTM.length_frame,pub];omega

theorem blank_valid (f : D.Fits) : D.Valid (D.pk [],.aborted,[]) := by
  have init := D.initial_valid f [] (by simp)
  exact ⟨init.canonical,init.publicBound,init.count,init.entries,rfl⟩

theorem encoded_keys (f : D.Fits) (i : Fin D.p.n) : (D.indexed i).length≤D.keyWidth := by
  by_cases hit : i=D.j
  · simp [indexed,GenericThresholdSig.SecurityTrace.hidden,hit]
  · have mem : i∈D.left++D.right := by
      have hi := List.mem_finRange i
      rw [f.slots] at hi
      simpa [hit] using hi
    obtain ⟨z,hz,e⟩ := f.keys i mem
    have w := (GenericThresholdDec.Bounds.keys_le _ _ hz).2
    have n := i.isLt
    simp [indexed,GenericThresholdSig.SecurityTrace.hidden,hit,GenericThresholdDec.serverKey,unary,GGM.length_encodeTuple',keyWidth,←e];omega

theorem setup_keys (f : D.Fits) (i : ℕ) (hi : i∈GenericThresholdSig.IndexScan.indices D.p.n) : (D.key i).length≤D.keyWidth := by
  have mem : i∈Finset.Icc 1 D.p.n := by simpa [GenericThresholdSig.IndexScan.indices] using hi
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp mem
  let j : Fin D.p.n := ⟨i-1,by omega⟩
  have num : j.val+1=i := by dsimp [j];omega
  have h := KeyAverage.packed_share D.indexed j
  change (share D.p.n (encodeTuple (List.ofFn D.indexed)) i).length≤_
  rw [←num,h];exact D.encoded_keys f j

theorem open_fit (f : D.Fits) : D.aux.length*(2*((implementation D.p D.b D.sharing D.cipher).machine ThresholdDec.Alg.dec).time+1)≤D.B ∧
    ∀ w∈ThresholdSigningJobs.prefixes (ThresholdDec.paramsWord D.p) D.aux,w.length≤D.B := by
  have enough := f.enough
  have len := congrArg List.length f.slots
  simp at len
  have sz : D.aux.length≤D.p.n := by simp [aux];omega
  constructor
  · have bound := Nat.mul_le_mul_right (2*((implementation D.p D.b D.sharing D.cipher).machine ThresholdDec.Alg.dec).time+1) sz
    unfold allocation openWidth at enough;omega
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have h := D.encoded_keys f i
    simp [GGM.length_encodeTuple'];unfold allocation at enough;omega

theorem challenge_fit (f : D.Fits) (pk : Word) (L : Finset ℕ) (log : Hybrid.ChallengeLog) (ks : List Word)
    (v : D.Valid (pk,.active L,log)) (len : ks.length=D.p.n) (eqn : encodeTuple ks=pk)
    (m d w : Word) (msg : ThresholdDec.IsMsg D.p m) (hd : d.length≤D.T)
    (width : FixedWidth GenericThresholdDec.words (GenericThresholdDec.sp D.p) D.sharing (ThresholdDec.IsMsg D.p) D.k)
    (hw : w∈(SecretSharing.share (Z:=GenericThresholdDec.words) (GenericThresholdDec.sp D.p) D.sharing m).support) :
    ThresholdCCAPrepare.Fits D.p D.b D.cipher D.B D.k D.j L ks w d (encode (pk,.active L,log)) := by
  have cap := ThresholdCCAChallengeWidth.fits D.p D.b D.sharing D.cipher D.k D.j L ks m d (encode (pk,.active L,log)) w width v.phase.1 len msg hw
  have enough := f.enough
  have bound : ThresholdCCAChallengeWidth.capacity D.p.n D.k (PKE.cost D.cipher) (PKE.paramsWord D.b).length
      (encodeTuple ks).length (encFinset L).length d.length (encode (pk,.active L,log)).length≤D.B := by
    apply le_trans _ (show D.width≤D.B by unfold allocation at enough;omega)
    unfold Data.width ThresholdCCAChallengeWidth.capacity
    rw [eqn]
    have pub : pk.length≤D.pub := v.publicBound
    have cor := v.phase.2
    have sta := D.state_bound _ v
    omega
  exact ⟨cap.authorized,cap.len,fun a h => (cap.keys a h).trans bound,cap.pk.trans bound,cap.setWidth.trans bound,
    cap.ad.trans bound,cap.state.trans bound,cap.pw.trans bound,cap.word.trans bound,cap.kWidth.trans bound,cap.sharing,
    cap.masked.trans bound,cap.lr.trans bound,fun xs hx => (cap.vector xs hx).trans bound⟩

end Foundations.ThresholdCCAPorts.Data
