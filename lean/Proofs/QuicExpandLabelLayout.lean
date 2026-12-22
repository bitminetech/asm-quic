import Proofs.QuicExpandLabelReference
import Proofs.QuicHkdfExtractEncoding
import Proofs.AsmCrypto.HKDFSHA256.ExpandContract

namespace Quic.ExpandLabel
open Quic.HkdfExtract (Addr atByte within Stack slice plus)
open Crypto.HKDFSHA256 (ExpandBuffers ExpandData ExpandPublic)
open Crypto.HMACSHA256 (EncodedByteList regionSlice)
open Crypto.Reference (ByteList hkdfExpandBytes)

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
variable {low a : Addr} {n k depth i j : Nat} {code : Addr → Prop} {x y : Input}
variable {m t : Arm64.Memory}

/-- The child stack ends before the staging region. The wrapper owns
the whole allocation, including any caller spill slots between them. -/
structure Layout (low : Addr) (n depth k : Nat) : Prop where
  stack : Stack low n
  below : depth ≤ k
  aligned : k % 8 = 0
  room : k + 464 ≤ n

def buffers (low : Addr) (depth k : Nat) : ExpandBuffers :=
  ⟨slice low k 56, slice low (k+56) 104, atByte low (k+160),
    slice low (k+168) 208, slice low (k+376) 88, slice low 0 depth⟩

theorem Layout.valid (h : Layout low n depth k)
    (free : ∀ p, code p → ¬ within low n p) : (buffers low depth k).Valid code := by
  have fit := h.room
  have gap := h.below
  have v := h.stack
  refine ⟨v.valid (by omega) (by omega),v.valid (by omega) (by omega),?_,
    v.valid (by omega) (by omega),v.valid (by omega) (by omega),v.valid (by omega) (by omega),
    ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact v.valid (i:=k+160) (j:=8) (by omega) (by omega)
  all_goals try
    simp only [ExpandBuffers.lengthRegion,buffers]
    first
    | exact v.disjoint (by omega) (by omega) (by omega)
    | exact v.disjoint (k:=k+160) (l:=8) (by omega) (by omega) (by omega)
  intro p on hit
  apply free p on
  rcases hit with r | r | r
  · exact v.sub (i:=k+168) (j:=208) (by omega) (by omega) _ r
  · exact v.sub (i:=k+376) (j:=88) (by omega) (by omega) _ r
  · exact v.sub (i:=0) (j:=depth) (by omega) (by omega) _ r

structure Staged (low : Addr) (k : Nat) (m : Arm64.Memory) (x : Input) : Prop where
  admitted : Admitted x
  prk : EncodedByteList m (atByte low k) (key x)
  label : EncodedByteList m (atByte low (k+56)) (info x)
  length : m.read64 (atByte low (k+160)) = BitVec.ofNat 64 x.length
  scratch : m.read64 (atByte low (k+168)) = 208#64
  capacity : m.read64 (atByte low (k+376)) = 88#64

theorem Staged.data (h : Staged low k m x) :
    ExpandData (buffers low depth k) m (key x) (info x) x.length := by
  have a := h.admitted
  obtain ⟨prk,label⟩ := layouts a
  exact ⟨prk,label,Nat.le_refl _,Nat.le_refl _,by change 56 < 2^64;decide,
    by change 104 < 2^64;decide,by rw [keySize a];decide,
    Nat.lt_of_le_of_lt (infoBound a) (by decide),h.prk,h.label,
    Nat.lt_of_le_of_lt a.2.2.2 (by decide),h.length,by change 8 ≤ 208;decide,
    by change 208 < 2^64;decide,h.scratch,by change 8 ≤ 88;decide,
    by change 88 < 2^64;decide,h.capacity⟩

def SameSize (x y : Input) :=
  x.label.length = y.label.length ∧ x.context.length = y.context.length ∧ x.length = y.length

theorem arguments (l : Admitted x) (r : Admitted y) (pub : SameSize x y) :
    ExpandPublic (buffers low depth k) (buffers low depth k) (key x) (info x) (key y) (info y)
      x.length y.length := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,pub.2.2,rfl,rfl,rfl,(keySize l).trans (keySize r).symm,rfl,?_⟩
  rw [infoSize,infoSize,pub.1,pub.2.1]

theorem outputByte (h : EncodedByteList t (atByte low (k+376))
    ⟨88,24,hkdfExpandBytes (key x).bytes (info x).bytes x.length⟩) (hi : i < x.length) :
    (reference x)[i]? = some (UInt8.ofBitVec (t.read8 (atByte low (k+400+i)))) := by
  have sz : i < (hkdfExpandBytes (key x).bytes (info x).bytes x.length).size := by simpa
  have data := h.bytes ⟨i,sz⟩
  change t.read8 (atByte (atByte low (k+376)) (24+i)) =
    (hkdfExpandBytes (key x).bytes (info x).bytes x.length)[i]!.toBitVec at data
  rw [plus,← Nat.add_assoc] at data
  rw [show k+376+24 = k+400 by omega] at data
  rw [data,getElem!_pos (hkdfExpandBytes (key x).bytes (info x).bytes x.length) i sz,
    reference,Array.getElem?_toList,getElem?_pos _ _ (by exact sz)]
  rfl

end Quic.ExpandLabel
