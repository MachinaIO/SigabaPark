import Definitions.Def_Foundations_RevocationTreeSenderPrep
import Definitions.Def_Foundations_RevocationTreeSenderOutput
import Definitions.Def_Foundations_RevocationTreeMachineCalls

/-! # Compiled broadcast sender
Boneh–Shoup §5.6, construction (5.35). The input is the packed setup tape
and the content message. A single fresh body key is sampled. The body call
is made once and the wrapping machine is re-entered once per cover slot.
Every frame, key extraction, and header label is handled by tape programs.
-/
namespace Foundations.RevocationTree.Sender
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing

def indices (h : ℕ) (us : List Word) := us.map (Setup.nodes h).idxOf

def prepSize (h L : ℕ) (p q : Cipher.Params) :=
  SenderPrep.size p q ((Setup.nodes h).length*p.keyLen) L

noncomputable def field (h L : ℕ) (p q : Cipher.Params) (I J : Impl Cipher.sig) :=
  prepSize h L p q + (Call.single (I.machine Cipher.Alg.enc)).time +
    (Call.single (J.machine Cipher.Alg.enc)).time + h + 1

def finalSize (F n : ℕ) := (n+1)*(4*F+6)

noncomputable def machine (h : ℕ) (f : Leaf h → Bool) (L : ℕ) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) :=
  let us := cover h f
  let F := field h L p q I J
  let N := Batch.capacity F (us.length+1)
  let E := Call.single (I.machine Cipher.Alg.enc)
  let D := Call.single (J.machine Cipher.Alg.enc)
  let Q := SenderOutput.machine (finalSize F us.length) us
  (SenderPrep.machine p q (prepSize h L p q) (indices h us)).andThenLin
    ((Carry.onFirst D N).andThenLin ((Batch.rotate N).andThenLin (Batch.machine E Q F us.length 1)))

theorem wrap_calls (h : ℕ) (p : Cipher.Params) (I : Impl Cipher.sig) (t k : Word) (us : List Word) :
    Batch.allCalls (Call.single (I.machine Cipher.Alg.enc))
        (SenderPrep.requests (Cipher.paramsWord p) t k p.keyLen (indices h us)) =
      (wrap p I (Setup.tableKey h p.keyLen t) k us).map (List.map Prod.snd) := by
  induction us with
  | nil => simp [indices,SenderPrep.requests,Batch.allCalls,wrap,PMF.pure_map]
  | cons u us ih =>
    change ((Call.single _).run (encodeTuple [_,Setup.tableKey h p.keyLen t u,k])).bind _ = _
    rw [Call.encrypt_run,wrap,PMF.map_bind]
    congr 1
    funext c
    change (Batch.allCalls (Call.single (I.machine Cipher.Alg.enc)) (SenderPrep.requests (Cipher.paramsWord p) t k p.keyLen (indices h us))).map (c :: ·) = _
    rw [ih,PMF.map_comp,PMF.map_comp]
    rfl

theorem machine_run (h : ℕ) (f : Leaf h → Bool) (L : ℕ) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) (t m : Word) (ht : t.length = (Setup.nodes h).length*p.keyLen)
    (hm : m.length ≤ L) :
    (machine h f L p q I J).run (encodeTuple [t,m]) =
      (encrypt h f p q I J (Setup.tableKey h p.keyLen t) m).map SenderOutput.wire := by
  let us := cover h f
  let n := us.length
  let F := field h L p q I J
  let N := Batch.capacity F (n+1)
  let O := finalSize F n
  let E := Call.single (I.machine Cipher.Alg.enc)
  let D := Call.single (J.machine Cipher.Alg.enc)
  let Q := SenderOutput.machine O us
  have hE : E.time ≤ F := by dsimp [E,F,field];omega
  have hD : D.time ≤ F := by dsimp [D,F,field];omega
  have hheight : h ≤ F := by dsimp [F,field];omega
  have hNO : N ≤ O := by
    unfold N O Batch.capacity finalSize
    exact Nat.mul_le_mul_left _ (by omega)
  have hFO : F ≤ O := by
    dsimp [O,finalSize]
    rw [Nat.succ_mul];omega
  have hP : SenderPrep.size p q t.length m.length ≤ prepSize h L p q := by
    simp only [prepSize,SenderPrep.size,ht];omega
  rw [machine,Machine.run_andThenLin,SenderPrep.run_machine _ _ _ _ _ _ hP,PMF.bind_map,
    encrypt,PMF.map_bind]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hkl := BitString.length_of_mem_support_uniformList hk
  let req := SenderPrep.requests (Cipher.paramsWord p) t k p.keyLen (indices h us)
  have lreq : req.length = n := by simp [req,SenderPrep.requests,indices,n]
  have each (v : Word) (hv : v ∈ req) : v.length ≤ F := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    have hs : (SenderPrep.slice t p.keyLen i).length ≤ p.keyLen := List.length_take_le ..
    simp only [SenderPrep.arg,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,hkl]
    dsimp [F,field,prepSize,SenderPrep.size];omega
  let b := SenderPrep.arg (Cipher.paramsWord q) k m
  have lb : b.length ≤ F := by
    simp only [b,SenderPrep.arg,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,hkl]
    dsimp [F,field,prepSize,SenderPrep.size];omega
  have fits (v : Word) (hv : v.length ≤ F) : (MultiTapeTM.frame v ++ encodeTuple req).length ≤ N := by
    change (encodeTuple (v::req)).length ≤ N
    have H := Glue.length_encodeTuple_le (v::req) F (by simpa using And.intro hv each)
    simpa [N,Batch.capacity,lreq] using H
  change ((Carry.onFirst D N).andThenLin ((Batch.rotate N).andThenLin
    (Batch.machine E Q F n 1))).run (encodeTuple (b::req)) = _
  rw [Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst D N b (encodeTuple req) (fits b lb),
    show D.run b = Cipher.enc q J k m from Call.encrypt_run ..,PMF.bind_map]
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
  let W := wrap p I (Setup.tableKey h p.keyLen t) k us
  calc
    _ = (Cipher.enc q J k m).bind (fun body => W.bind fun hdr => PMF.pure (SenderOutput.wire (hdr,body))) := by
      apply Probability.PMF.bind_congr_on_support
      intro body hb
      have hb' := hb
      rw [← Call.encrypt_run] at hb'
      have bl := (ElGamalM.length_le_time_of_mem D _ body hb').trans hD
      rw [Machine.run_andThenLin,Batch.rotate_run N body (encodeTuple req) (fits body bl),PMF.pure_bind]
      have hall : ∀ v ∈ req++[body], v.length ≤ F := by
        intro v hv
        rcases List.mem_append.mp hv with hv | hv
        · exact each v hv
        · simpa using (List.mem_singleton.mp hv) ▸ bl
      have batch := Batch.run_machine E Q F req [body] hE hall
      simp only [lreq,List.length_singleton,Batch.encode_append,encodeTuple_single] at batch
      rw [batch,show Batch.allCalls E req = W.map (List.map Prod.snd) from wrap_calls ..,PMF.bind_map]
      apply Probability.PMF.bind_congr_on_support
      intro hdr hh
      obtain ⟨labels,wrapped⟩ := wrap_support p I (Setup.tableKey h p.keyLen t) k us hdr hh
      have count : hdr.length = n := by simpa [n] using congrArg List.length labels
      have sizes (z : Word × Word) (hz : z ∈ hdr) : z.1.length ≤ F ∧ z.2.length ≤ F := by
        have hz' : z.1 ∈ us := labels ▸ List.mem_map_of_mem (f := Prod.fst) hz
        have hz'' := wrapped z hz
        rw [← Call.encrypt_run] at hz''
        exact ⟨(Receiver.cover_depth h f _ hz').trans hheight,
          (ElGamalM.length_le_time_of_mem E _ _ hz'').trans hE⟩
      have cipherFields : ∀ v ∈ hdr.map Prod.snd, v.length ≤ F := by
        intro v hv
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
        exact (sizes z hz).2
      have hi := Glue.length_encodeTuple_le (body::hdr.map Prod.snd) F (by simpa using And.intro bl cipherFields)
      have sizeIn : (encodeTuple (body::hdr.map Prod.snd)).length ≤ O := by
        apply LE.le.trans hi
        simpa [N,Batch.capacity,count] using hNO
      have sizeHead := Receiver.entries_bound (F+1) hdr (fun z hz =>
        ⟨Nat.lt_succ_of_le (sizes z hz).1,Nat.lt_succ_of_le (sizes z hz).2⟩)
      have hsHead : (Receiver.entries hdr).length ≤ O := by
        apply sizeHead.trans
        simp only [Receiver.inputBound,count,O,finalSize]
        have eq : 4*(F+1)+2 = 4*F+6 := by omega
        rw [eq,Nat.succ_mul n];omega
      change (SenderOutput.machine O us).run (encodeTuple (body::hdr.map Prod.snd)) = _
      rw [← labels]
      exact SenderOutput.run_machine O hdr body sizeIn hsHead (fun z hz =>
        ⟨(sizes z hz).1.trans hFO,(sizes z hz).2.trans hFO⟩)
    _ = _ := by rw [PMF.bind_comm];rfl

/-- Explicit machine-cost accounting, with a fixed sixth power on the re-entered cipher. -/
noncomputable def costBound (h : ℕ) (f : Leaf h → Bool) (L : ℕ) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) :=
  let us := cover h f
  let n := us.length
  let F := field h L p q I J
  let N := Batch.capacity F (n+1)
  let Q := SenderOutput.machine (finalSize F n) us
  500000 * SenderPrep.costBound p q (prepSize h L p q) (Setup.nodes h).length n *
    (500000*(Carry.onFirstFactor N*Call.singleCost (J.machine Cipher.Alg.enc).cost)*
      (500000*(GGMHM.KM*(16*N+20)^2)*(MLoop.loopC (Batch.rotate N) Q N n *
        (Call.singleCost (I.machine Cipher.Alg.enc).cost)^6)))

theorem machine_cost (h : ℕ) (f : Leaf h → Bool) (L : ℕ) (p q : Cipher.Params)
    (I J : Impl Cipher.sig) : (machine h f L p q I J).cost ≤ costBound h f L p q I J := by
  have H (i : ℕ) (hi : i ∈ indices h (cover h f)) : i ≤ (Setup.nodes h).length := by
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    exact List.idxOf_le_length
  have P := SenderPrep.machine_cost p q (prepSize h L p q) (Setup.nodes h).length _ H
  simp only [indices,List.length_map] at P
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ P)
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Carry.cost_onFirst_le ..).trans
    (Nat.mul_le_mul_left _ (Call.single_cost _))))
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply Nat.mul_le_mul (Nat.mul_le_mul_left _ (Batch.rotate_cost _))
  exact (Batch.machine_cost ..).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Call.single_cost _) _))

end Foundations.RevocationTree.Sender
