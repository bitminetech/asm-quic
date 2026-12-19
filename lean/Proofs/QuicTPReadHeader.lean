import Proofs.QuicTPReadBadSize
import Proofs.QuicTPReadFill

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open EthLib.Networking.Quic (Varint)

variable {b : Buffers} {m : Bytes} {cur first : Address} {wire tail body : Wire} {id n : Varint}

def headerEnd (cur : Address) (wire tail : Wire) :=
  cur + BitVec.ofNat 64 (width wire) + BitVec.ofNat 64 (width tail)

structure Header (b : Buffers) (m : Bytes) (cur : Address) (wire : Wire)
    (id n : Varint) (first : Address) (body : Wire) : Prop where
  progress : cur.toNat + 2 ≤ first.toNat
  nonzero : first ≠ 0
  remaining : Remaining b m first body
  parsed : field wire =
    if n.val ≤ body.length then some (id.val,body.take n.val,body.drop n.val) else none

theorem Remaining.header (h : Remaining b m cur wire)
    (tag : (Varint.decodeList wire).toOption = some (id,tail))
    (size : (Varint.decodeList tail).toOption = some (n,body)) :
    Header b m cur wire id n (headerEnd cur wire tail) body := by
  have tag' : advance wire = some (id.val,tail) := by rw [advance_eq,tag];rfl
  have size' : advance tail = some (n.val,body) := by rw [advance_eq,size];rfl
  obtain ⟨a,_,mid⟩ := h.decode tag'
  obtain ⟨c,nz,left⟩ := mid.decode size'
  refine ⟨by unfold headerEnd;omega,nz,left,?_⟩
  rw [← readField_eq,readField,tag']
  simp [size',guard]
  split <;> rfl

theorem Header.distance (h : Header b m cur wire id n first body) :
    (b.stop - first).toNat = body.length := by
  rw [h.remaining.segment.distance,BitVec.toNat_ofNat]
  have := h.remaining.stop
  exact Nat.mod_eq_of_lt (by omega)

theorem number_nat (n : Varint) : (BitVec.ofNat 64 n.val).toNat = n.val := by
  rw [BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have bound : n.val < 2^62 := n.isLt
  omega

theorem Header.check (h : Header b m cur wire id n first body) :
    (BitVec.ofNat 64 n.val).toNat ≤ (b.stop - first).toNat ↔ n.val ≤ body.length := by
  rw [h.distance,number_nat]

theorem Header.value (h : Header b m cur wire id n first body) (fit : n.val ≤ body.length) :
    let last := first + BitVec.ofNat 64 n.val
    field wire = some (id.val,body.take n.val,body.drop n.val) ∧
    Segment b m first last (body.take n.val) ∧ Remaining b m last (body.drop n.val) ∧
    last.toNat = first.toNat + n.val ∧ last ≠ 0 ∧
    (body.drop n.val).length + 2 ≤ wire.length := by
  have eq := h.parsed.trans (if_pos fit)
  have len := field_bound eq
  have := h.remaining.stop
  have := h.progress
  have addr : (first + BitVec.ofNat 64 n.val).toNat = first.toNat + n.val :=
    Quic.Copy.address_toNat first n.val (by omega)
  exact ⟨eq,h.remaining.take n.val fit,h.remaining.drop n.val fit,addr,
    by intro zero;rw [zero] at addr;simp at addr;omega,by omega⟩

end Quic.TPRead.Registered
