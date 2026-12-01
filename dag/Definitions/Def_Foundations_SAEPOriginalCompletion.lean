import Definitions.Def_Foundations_OAEPOriginalCompletion
import Definitions.Def_Foundations_RSATDF_MachAssembly
import Definitions.Def_Foundations_SAEPPlusRSA
import Definitions.Def_Foundations_RSATDF_MachCommon
/-! Instantiation of the checksum comparison with the actual generated RSA
modulus. Malformed ciphertexts and representatives outside the implicit
leading-zero range reject before the padding oracle is used. -/
namespace Foundations.SAEPOriginalCompletion
open SigabaNeo Cslib Cslib.Probability ROM OAEPGuardedGame OAEPPlusROM SAEPPlusRSA
open scoped ENNReal

def image (N e : ℕ) (x : Word) := digits N.size ((number x)^e%N)
def root (w : Widths) (N d : ℕ) (c : Word) : Word :=
  let x := (number c)^d%N
  if c.length=N.size ∧ number c<N ∧ x<2^(width w) then digits (width w) x
  else List.replicate (width w+1) false

theorem number_digits (W x : ℕ) (small : x<2^W) : number (digits W x)=x := by
  simp only [number,digits,List.reverse_reverse,RSATDF.MachCommon.natWord_eq_toBits]
  exact ModArith.toBits_lt_val small
theorem digits_number (x : Word) : digits x.length (number x)=x := by
  have eq := SigabaNeo.Lattices.Algo.toBits_val x.reverse
  rw [List.length_reverse] at eq
  simp [digits,number,RSATDF.MachCommon.natWord_eq_toBits,eq]

theorem exponents (rp : RSA.Params) (p q : ℕ) (key : (p,q)∈RSA.primePairs rp.primeBits rp.e) :
    rp.e*exponent rp.e ((p-1)*(q-1))%((p-1)*(q-1))=1 := by
  obtain ⟨hp,hq,hd,_,_⟩ := RSATDF.MachAssembly.primePairs_facts key
  obtain ⟨⟨pOK,qOK⟩,_⟩ := Finset.mem_filter.mp key |>.imp (fun h => Finset.mem_product.mp h) id
  let phi := (p-1)*(q-1)
  have gt : 1<phi := by
    have pp := hp.two_le;have qq := hq.two_le
    by_cases h : p=2
    · have := Nat.mul_le_mul (show 1≤p-1 by omega) (show 2≤q-1 by omega);dsimp [phi];omega
    · have := Nat.mul_le_mul (show 2≤p-1 by omega) (show 1≤q-1 by omega);dsimp [phi];omega
  letI : NeZero phi := ⟨by omega⟩
  have cp : rp.e.Coprime phi := Nat.Coprime.mul_right (Finset.mem_filter.mp pOK).2.2 (Finset.mem_filter.mp qOK).2.2
  have eq := ZMod.coe_mul_inv_eq_one rp.e cp
  unfold exponent
  change rp.e*((rp.e:ZMod phi)⁻¹).val%phi=1
  rw [←ZMod.val_natCast,Nat.cast_mul,ZMod.natCast_zmod_val,eq,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt gt]

theorem dec_law (w : Widths) (rp : RSA.Params) (p q : ℕ) (key : (p,q)∈RSA.primePairs rp.primeBits rp.e)
    (y : Word) :
    let N := p*q
    let d := exponent rp.e ((p-1)*(q-1))
    OAEPSharedPorts.dec true w (image N rp.e) (root w N d) y=SAEPPlusRSA.dec w N d y := by
  intro N d
  let x := (number y)^d%N
  by_cases legal : y.length=N.size ∧ number y<N ∧ x<2^(width w)
  · obtain ⟨len,lt,small⟩ := legal
    have ⟨hp,hq,hd,_,_⟩ := RSATDF.MachAssembly.primePairs_facts key
    have pow : x^rp.e%N=number y :=
      RSATDF.MachineLemmas.rsa_inv hp hq hd (by simpa [Nat.mul_comm,d] using exponents rp p q key) lt
    have eq : image N rp.e (digits (width w) x)=y := by
      rw [image,number_digits _ _ small,pow,←len,digits_number]
    simp only [OAEPSharedPorts.dec,root,show (number y)^d%N=x from rfl,len,lt,small,and_self,
      ite_true,eq];simp [SAEPPlusRSA.dec,len,not_le.mpr lt,not_le.mpr small,←show x=(number y)^d%N from rfl]
  · have bad : root w N d y=List.replicate (width w+1) false := if_neg legal
    have reject : saepUnpad w (List.replicate (width w+1) false) = pure none := by
      simp [saepUnpad,width]
    have left : OAEPSharedPorts.dec true w (image N rp.e) (root w N d) y=pure none := by
      simp only [OAEPSharedPorts.dec,bad,ite_true,reject,ite_self]
    rw [left];unfold SAEPPlusRSA.dec
    by_cases inv : y.length≠N.size ∨ N≤number y
    · simp [inv]
    · have far : 2^(width w)≤x := by omega
      simp [inv,←show x=(number y)^d%N from rfl,far]

theorem enc_law (w : Widths) (N e : ℕ) (m : Word) :
    OAEPSharedPorts.enc true w (image N e) m=SAEPPlusRSA.enc w N e m := rfl

theorem sparse (rp : RSA.Params) (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty)
    (m t : ℕ) (A : Machine 3) (b : Bool) :
    CloseTo ((SAEPPlusRSA.game rp keys m t A b).map Prod.fst)
      ((RSA.modLaw rp keys).bind fun pq =>
        let N := pq.1*pq.2
        let w := widths N m t
        OAEPOriginalCompletion.sparse true w (image N rp.e) (root w N (exponent rp.e ((pq.1-1)*(pq.2-1))))
          A b (encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t])))
      (A.time*((2:ℝ≥0∞)^t)⁻¹) := by
  unfold SAEPPlusRSA.game
  rw [PMF.map_bind]
  apply CloseTo.bind_right;intro pq hk
  have key : pq∈RSA.primePairs rp.primeBits rp.e := by
    simpa [RSA.modLaw,Probability.PMF.mem_support_uniformOfFinset_iff] using hk
  let N := pq.1*pq.2
  let d := exponent rp.e ((pq.1-1)*(pq.2-1))
  let w := widths N m t
  let inp := encodeTuple (RSA.paramsWords rp++[digits N.size N,unary m,unary t])
  have eq := OAEPOriginalCompletion.fixed true w (image N rp.e) (root w N d) b A inp
  have de : OAEPSharedPorts.dec true w (image N rp.e) (root w N d)=SAEPPlusRSA.dec w N d :=
    funext (dec_law w rp pq.1 pq.2 key)
  have en : OAEPSharedPorts.enc true w (image N rp.e)=SAEPPlusRSA.enc w N rp.e := rfl
  rw [de,en] at eq
  rw [show (ROM.runAdversary (params w) A (scheme (fun x => decide (x.length=m))
      (SAEPPlusRSA.enc w N rp.e) (SAEPPlusRSA.dec w N d) b) inp ([],empty)).map Prod.fst=_ from eq]
  exact (OAEPChecksumTables.coupled true w (image N rp.e) (root w N d) b A inp).symm
end Foundations.SAEPOriginalCompletion
