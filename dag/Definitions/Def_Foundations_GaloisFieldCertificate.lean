import Definitions.Def_Foundations_GaloisFrobenius

/-! Kernel-checked Frobenius certificate for the GCM pentanomial.
The hexadecimal values are successive squarings, low bit first.
The inverse witness proves coprimality at the unique prime divisor of 128. -/
namespace Foundations.GaloisFieldCertificate
open Cslib GaloisPolynomial GaloisFrobenius
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

def check (a : ℕ) : List ℕ → ℕ → Bool
  | [],b => a==b
  | c::cs,b => decide (a<2^128) && (times a a==c) && check c cs b

theorem checked (a b : ℕ) (xs : List ℕ) (h : check a xs b=true) :
    elt b=(elt a)^(2^xs.length) := by
  induction xs generalizing a with
  | nil => simp [check] at h; simp [h]
  | cons c cs ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rw [ih c h.2,← h.1.2,times_eq a a h.1.1,← sq,← pow_mul]
    simp [pow_succ,Nat.mul_comm]

def middle : ℕ := 0x61651fea6b5832b944e598a795a299f6
def inverseWitness : ℕ := 0x9e4af928ddbc838a41a8cafd2c95b018

private theorem segment0 : elt 0x4015 = (elt 0x2)^(2^8) := by
  exact checked 0x2 0x4015 [0x4,
    0x10,
    0x100,
    0x10000,
    0x100000000,
    0x10000000000000000,
    0x87,
    0x4015] (by decide)

private theorem segment1 : elt 0x1001001111110961118fe6196978ef70 = (elt 0x4015)^(2^8) := by
  exact checked 0x4015 0x1001001111110961118fe6196978ef70 [0x10000111,
    0x100000000010101,
    0x10000000000000000000100010001,
    0x87000000010000000100000001,
    0x21caea0000000000000086,
    0x21cae93f7cfc8,
    0x4015044544105551550555040,
    0x1001001111110961118fe6196978ef70] (by decide)

private theorem segment2 : elt 0xc7f8a41756ad614d1a97936b620f481d = (elt 0x1001001111110961118fe6196978ef70)^(2^8) := by
  exact checked 0x1001001111110961118fe6196978ef70 0xc7f8a41756ad614d1a97936b620f481d [0x860140d2541486c693c692c775187987,
    0x8b69509b312d6501ea618e11df04ea1e,
    0xb715594eb7756558cad0352d30b311b4,
    0x1afdeffd35e5fde54e1a6f865fe82b9,
    0x11b4a30358935542218289f09c0659ed,
    0x83a513579eda579397b14587eebe264d,
    0x83ad91f69582bddf38d15180f9de45ad,
    0xc7f8a41756ad614d1a97936b620f481d] (by decide)

private theorem segment3 : elt 0x782d0a995dd3b01821777af80695052a = (elt 0xc7f8a41756ad614d1a97936b620f481d)^(2^8) := by
  exact checked 0xc7f8a41756ad614d1a97936b620f481d 0x782d0a995dd3b01821777af80695052a [0xbb844bf6957599a6e94bf5687ccf4c39,
    0x2c3bd83d0661350d5aadb3837634c244,
    0x24f6fc2353c7f2321f726995c3f33829,
    0x150e344316f35f82a5b7efc52c5e9c53,
    0xcbe66ebbc72d228a891738c79d5ad319,
    0xd331a77342cf2867fbb824714f38f6c2,
    0x60dcdee4d2f1fc9262609e6968de22b0,
    0x782d0a995dd3b01821777af80695052a] (by decide)

private theorem segment4 : elt 0x1854548bb6f4de8e1794c9c6116bca12 = (elt 0x782d0a995dd3b01821777af80695052a)^(2^8) := by
  exact checked 0x782d0a995dd3b01821777af80695052a 0x1854548bb6f4de8e1794c9c6116bca12 [0xcec3202236b9330fde0a74a95b11a7b2,
    0xcad1b2dd09125a5f800a7b44dd8e7a70,
    0xd3f537e04c700e277016c540c190dd74,
    0x20b022e1c1d1bc0809bbaa007aff17a4,
    0x1c621e475a73acaea5ea62f173a564de,
    0xeaab3a58b8a02fe2c1d3ada9e183a6f8,
    0xdffeae5cfc8592a22ee29c077314ee0d,
    0x1854548bb6f4de8e1794c9c6116bca12] (by decide)

private theorem segment5 : elt 0xe316b61772920218fe1d7816d9eb81fd = (elt 0x1854548bb6f4de8e1794c9c6116bca12)^(2^8) := by
  exact checked 0x1854548bb6f4de8e1794c9c6116bca12 0xe316b61772920218fe1d7816d9eb81fd [0xa7ddbe68af10b36c5046371c4cc9eaa8,
    0xc7c20e0075b34cb3e77bd7620dd51099,
    0xeed7a7597ab9140ee385088258930c85,
    0xd3807dd9d6a39649d9bf3b428f207eec,
    0x64fb855fc75b066a7d1adaba58301148,
    0x710a093e99bb9946aba3d15b0b675aaa,
    0xafc267d97044a1c866216c6f770b3b1e,
    0xe316b61772920218fe1d7816d9eb81fd] (by decide)

private theorem segment6 : elt 0x740252435434bd93e213b075ac781973 = (elt 0xe316b61772920218fe1d7816d9eb81fd)^(2^8) := by
  exact checked 0xe316b61772920218fe1d7816d9eb81fd 0x740252435434bd93e213b075ac781973 [0xfbcf8c1e442c8cf5b87c1159421de6c0,
    0x4d328e5ae8b1bde5687634c0bd8f66a6,
    0x4d758c29eeb484f7c8b21bf16608e4db,
    0x97da6d2e8f7686d939b53119c4b7496,
    0x60488351c7403436ccbb31a458da0423,
    0x3c5814a4c792b3beaba321469362905f,
    0xf6fd92c58b52c44dfbcf513b18b860f7,
    0x740252435434bd93e213b075ac781973] (by decide)

private theorem segment7 : elt 0x61651fea6b5832b944e598a795a299f6 = (elt 0x740252435434bd93e213b075ac781973)^(2^8) := by
  exact checked 0x740252435434bd93e213b075ac781973 0x61651fea6b5832b944e598a795a299f6 [0xb7740311b0146782bb228613735755a8,
    0x14a4e774428f86a14e059e6f77db9735,
    0x9f07d44ae7b5f72d6728ba4f8b5ad996,
    0x783e0e827a3c43a2e68d429870a86444,
    0x9ed6f0fd3b898356dddef6f866a8cb3a,
    0x3dd46c137e3f5775ac6ea52692d6e84f,
    0xf64e2b2e01a1818581aae137a9a1f2ac,
    0x61651fea6b5832b944e598a795a299f6] (by decide)

private theorem segment8 : elt 0xcafd0f1dee4b13f4f9104edc7cd7c419 = (elt 0x61651fea6b5832b944e598a795a299f6)^(2^8) := by
  exact checked 0x61651fea6b5832b944e598a795a299f6 0xcafd0f1dee4b13f4f9104edc7cd7c419 [0x7c9d30e6ed40cbc30e4292c6d87e2a65,
    0xc2c57e31da2ff653d47f657d9736a3bc,
    0xe325ada8d4bf8eff55cb32146561a494,
    0xbf884491f010fcf92b42640baf97546a,
    0x744ff1cc6c4147e96f55c63e138b0f6a,
    0xf72d4a117bba9cee44bd30ca7a959c35,
    0x31f9706e56dcd7c9dd3c39ec2fcb97ec,
    0xcafd0f1dee4b13f4f9104edc7cd7c419] (by decide)

private theorem segment9 : elt 0x79a3d532b4dca977042a87c2811ee47a = (elt 0xcafd0f1dee4b13f4f9104edc7cd7c419)^(2^8) := by
  exact checked 0xcafd0f1dee4b13f4f9104edc7cd7c419 0x79a3d532b4dca977042a87c2811ee47a [0xc6b603373b7fff4c92f4024ed5a0366e,
    0xfb4b047c029d81bde9408400053759bb,
    0x5c12435b486ac2b0022c6b03d1e52223,
    0xdeb4814466d6d45600cb1be4b63b5b3d,
    0x1c8f0314c1ca2c6a235138002e3dec62,
    0xaa94fa2a07db8f59b4fa968f61ea5bd8,
    0xbaed1a1f49ca7f891ec3403efa66966e,
    0x79a3d532b4dca977042a87c2811ee47a] (by decide)

private theorem segment10 : elt 0x92c0cf343ae063ad494fdfab6df42306 = (elt 0x79a3d532b4dca977042a87c2811ee47a)^(2^8) := by
  exact checked 0x79a3d532b4dca977042a87c2811ee47a 0x92c0cf343ae063ad494fdfab6df42306 [0xca74daf67fe0c93b13581fc7a95df199,
    0x92d3f21915a271738441bd78c444ed45,
    0x52525b16c4db307dfc4ce06bfdce9ed,
    0x59a044e544805b9900ed08440dda5eba,
    0xd6648859781bb4ef7800914cc52e273b,
    0x28266451a0c9c61d9ad1a02c574e9631,
    0x7c8647672078f3f4cd3c813afb78aa38,
    0x92c0cf343ae063ad494fdfab6df42306] (by decide)

private theorem segment11 : elt 0x40e2dfc1450698cadca8758ed620dd7b = (elt 0x92c0cf343ae063ad494fdfab6df42306)^(2^8) := by
  exact checked 0x92c0cf343ae063ad494fdfab6df42306 0x40e2dfc1450698cadca8758ed620dd7b [0x5574a07cca7cd737aca6f91a6abde544,
    0xbbada747894bc3dd879287c869f885c3,
    0x386db41096f62a8af50e0632f2a35f5b,
    0xefdb4540536482251843656b2ea8f397,
    0x864204566cee644df1c52011971b40b3,
    0x9f65220d0c78fc67048e86e374780c55,
    0x6c3124a15e087d323caadfab02ea679d,
    0x40e2dfc1450698cadca8758ed620dd7b] (by decide)

private theorem segment12 : elt 0x18fb3bc896b15739aba9209e72802626 = (elt 0x40e2dfc1450698cadca8758ed620dd7b)^(2^8) := by
  exact checked 0x40e2dfc1450698cadca8758ed620dd7b 0x18fb3bc896b15739aba9209e72802626 [0x217bea750913f0db29e30e4d37b882a1,
    0x18cc9c758f82f3a62452c0f06b2d5154,
    0xa2f988953ebab6d6ff4fc66638b9c77c,
    0x8b621a33b1f55be1b5cf3dbe01503955,
    0xa6403e49a18fdcec5bad32ffd131adf1,
    0xc7213453b5a004318da7ee035acac1d8,
    0xfab85890c72cf5bd42908c445873de98,
    0x18fb3bc896b15739aba9209e72802626] (by decide)

private theorem segment13 : elt 0xc77a431b17442dc246bdf85b5f5764d5 = (elt 0x18fb3bc896b15739aba9209e72802626)^(2^8) := by
  exact checked 0x18fb3bc896b15739aba9209e72802626 0xc77a431b17442dc246bdf85b5f5764d5 [0xe2ae4c18bc72d0b5584b1b8ff9fdbe53,
    0xbf7fe7e158f5e6b627fbbc64727757a3,
    0x74349545e390b89fc3ef36c9b75a0400,
    0xb377c7044aeb289debaf56677af1691d,
    0xdd4a597abff1c6d46b3da5829a07e0f,
    0x390a7a5685925c88fb31442bbbee4562,
    0xef0226d7d8c4f9088d931140ce80f4ca,
    0xc77a431b17442dc246bdf85b5f5764d5] (by decide)

private theorem segment14 : elt 0x821656934ab0df98a24abe27faf17b9 = (elt 0xc77a431b17442dc246bdf85b5f5764d5)^(2^8) := by
  exact checked 0xc77a431b17442dc246bdf85b5f5764d5 0x821656934ab0df98a24abe27faf17b9 [0xaaf58d8527dbb51e9cb66967210ef752,
    0xbea766c2fd57dce012c3142c06e2acc1,
    0x718b86e46755b667022ba9c65acbed68,
    0xeba2e73f8e06f46e77a7af910537779d,
    0x9a6d9a22e2bcf10bebbd0f52366f13ac,
    0x30930047648b0f33ab2b66ce2a82776c,
    0xdf6441de141c2ab56015a35f3e3c8cc5,
    0x821656934ab0df98a24abe27faf17b9] (by decide)

private theorem segment15 : elt 0x2 = (elt 0x821656934ab0df98a24abe27faf17b9)^(2^8) := by
  exact checked 0x821656934ab0df98a24abe27faf17b9 0x2 [0x6186189d20b819418606bb0e28094f06,
    0x2cb2ca78e3a46e6118637a81b61a75a5,
    0x34d34d3086928aeaebacd53e52b72998,
    0xc71c71c308249e75db490028e7b6cf92,
    0xebaebefbebaeb6db75d751453cf3b6ac,
    0x9a69a69a618618618a28a28a1451455a,
    0x24924924924924926db6db6db6db6da4,
    0x2] (by decide)

theorem first : elt 0x61651fea6b5832b944e598a795a299f6 = (elt 0x2)^(2^64) := by
  rw [segment7,segment6,segment5,segment4,segment3,segment2,segment1,segment0]
  simp only [← pow_mul]
  rfl

theorem second : elt 0x2 = (elt 0x61651fea6b5832b944e598a795a299f6)^(2^64) := by
  rw [segment15,segment14,segment13,segment12,segment11,segment10,segment9,segment8]
  simp only [← pow_mul]
  rfl

theorem full : theta^(2^128)=theta := by
  have h₁ : elt middle=theta^(2^64) := first.trans (congrArg (·^(2^64)) elt_two)
  have h₂ : theta=(elt middle)^(2^64) := elt_two.symm.trans second
  rw [h₁,← pow_mul] at h₂
  exact h₂.symm

theorem unit64 : (theta^(2^64)-theta)*elt inverseWitness = 1 := by
  have h₁ : elt middle=theta^(2^64) := first.trans (congrArg (·^(2^64)) elt_two)
  have hx : elt (middle ^^^ 2) = elt middle + theta := by
    simp only [elt,polyOfCode_xor,map_add]; rw [← elt_two]; rfl
  rw [← h₁, sub_eq_add_neg, show -theta=theta by linear_combination -theta*GaloisPolynomial.two,← hx,← times_eq _ _ (by decide : inverseWitness<2^128),
      show times (middle ^^^ 2) inverseWitness=1 by decide,elt_one]

end Foundations.GaloisFieldCertificate
