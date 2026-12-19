import Proofs.QuicTPReadWindow
import Proofs.QuicCopyReference
import Proofs.QuicCidIsReference
import Requirements.QuicVget

namespace Quic.TPRead
open Quic.Equal (Address ByteMemory address)
open EthLib.Networking.Quic (Varint)

def Stores (m : ByteMemory) (base : Address) (bs : Wire) : Prop :=
  ∀ i (h : i < bs.length), m (address base i) = bs[i].toBitVec

theorem cid_match {m : ByteMemory} {src key : Address} {v expected : Wire}
    (input : Stores m src v) (record : Stores m (address key CidIs.payloadOffset) expected) :
    CidIs.Matches m src key v.length expected.length ↔ matchesID expected v = true := by
  simp only [matchesID,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨size,le,eq⟩
    refine ⟨le,List.ext_getElem size ?_⟩
    intro i hi hj
    have same := eq i hi
    rw [input i hi,record i hj] at same
    exact congrArg UInt8.ofBitVec same
  · rintro ⟨le,rfl⟩
    refine ⟨rfl,le,?_⟩
    intro i hi
    exact (input i hi).trans (record i hi).symm

theorem cid_result {m : ByteMemory} {src key : Address} {v expected : Wire}
    (input : Stores m src v) (record : Stores m (address key CidIs.payloadOffset) expected) :
    CidIs.reference m src key v.length expected.length =
      (0,if matchesID expected v then 1 else 0) := by
  obtain ⟨status,yes,no⟩ := CidIs.referenceCorrect m src key v.length expected.length
  apply Prod.ext
  · exact status
  · simp only [cid_match input record] at yes no
    split
    · exact yes.mpr (by assumption)
    · exact no.mpr (by assumption)

theorem token_copy {before after : ByteMemory} {dst src : Address} {token : Wire}
    (input : Stores before src token) (size : token.length = 16)
    (fits : dst.toNat + 16 ≤ 2^64) (copy : Copy.Copied before after dst src 16) :
    Stores after dst token := by
  intro i hi
  have add : (address dst i).toNat = dst.toNat + i := Copy.address_toNat dst i (by omega)
  have inside : Copy.Inside dst 16 (address dst i) := by unfold Copy.Inside; omega
  rw [copy,if_pos inside,add,Nat.add_sub_cancel_left]
  exact input i hi

theorem scratch_bytes {m : ByteMemory} {src : Address} {wire : Wire} {count : Address}
    (input : Stores m src (window wire)) (size : count.toNat = (window wire).length) :
    Vget.wireBytes count m src = window wire := by
  unfold Vget.wireBytes
  rw [size]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have e : m (Vget.relativeAddress src i) = (window wire)[i].toBitVec := input i hj
    simp [e]

theorem scratch_result {m : ByteMemory} {src : Address} {wire : Wire} {count : Address}
    (input : Stores m src (window wire)) (size : count.toNat = (window wire).length) :
    Vget.reference (Vget.wireBytes count m src) =
    match (Varint.decodeList wire).toOption with
    | none => .error 2
    | some (n,_) => .ok (width wire,n.val,(window wire).drop (width wire)) := by
  rw [scratch_bytes input size,window_read]
  cases (Varint.decodeList wire).toOption <;> rfl

theorem scratch_width {m : ByteMemory} {src : Address} {wire : Wire} {count : Address}
    (input : Stores m src (window wire)) (size : count.toNat = (window wire).length) :
    Vget.width count m src = width wire := by
  cases wire with
  | nil =>
    have z : count = 0 := BitVec.eq_of_toNat_eq size
    simp [Vget.width,z,width]
  | cons b xs =>
    have nz : count ≠ 0 := by intro eq; simp [eq,window] at size
    have head := input 0 (by simp [window])
    simp [window,address] at head
    rw [Vget.width,if_neg nz,head,width]
    have pos : 0 < 2 ^ (Varint.selector b).val := Nat.pow_pos (by decide)
    rw [Varint.tailLength,Nat.sub_add_cancel pos]
    rfl

/-- The public decoder arguments do not require equality of the whole
    staging slot. It may already contain bytes from a private value. -/
theorem scratch_pair {m n : ByteMemory} {src : Address} {a b : Wire} {x y : Address}
    (left : Stores m src (window a)) (right : Stores n src (window b))
    (size : x.toNat = (window a).length) (size' : y.toNat = (window b).length)
    (span : a.length = b.length) (tag : width a = width b) :
    x = y ∧ Vget.width x m src = Vget.width y n src := by
  rw [scratch_width left size,scratch_width right size',tag]
  refine ⟨BitVec.eq_of_toNat_eq ?_,rfl⟩
  rw [size,size',copy_size,copy_size,span]

end Quic.TPRead
