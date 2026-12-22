import Proofs.QuicExpandLabelRISCV64Context
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}


structure Payload (p : Placement) (s t : RAMMachine) : Prop where
  secret : Secret p s t
  info : collect (view p t).byteAt (infoPtr s) (infoLen s) = encode (parameters p s)

theorem Payload.keep (h : Payload p s t) (e : Entry p base s perm)
    (d : Delta (stack s) i 8 (view p t).byteAt (view p u).byteAt)
    (lo : 168 ≤ i) (hi : i < 592) (sep : i+8 ≤ 192 ∨ 272 ≤ i) : Payload p s u := by
  have l := e.labels
  have c := e.contexts
  have b : infoLen s ≤ 74 := by unfold infoLen;omega
  have same : Same p s t u 192 (infoLen s) := sameDelta e d hi (by decide) (by omega)
  exact ⟨h.secret.keep e (sameDelta e d hi (by decide) (by omega)),
    (same.bytes e (by decide) (Nat.le_refl _) (by omega)).trans h.info⟩

structure Packed (p : Placement) (s t : RAMMachine) : Prop where
  payload : Payload p s t
  capacity : rd p t (slot s 21) = 104
  start : rd p t (slot s 22) = 24
  count : rd p t (slot s 23) = BitVec.ofNat 64 (infoLen s)
  length : rd p t (slot s 34) = (pointers s).length
  scratch : rd p t (slot s 35) = 208
  output : rd p t (slot s 61) = 88

theorem Packed.same (h : Packed p s t) (same : view p u = view p t) : Packed p s u := by
  have hdr := h.payload.secret.header
  have data := h.payload.secret.data
  have info := h.payload.info
  have words : rd p u = rd p t := by unfold rd;rw [same]
  refine ⟨⟨⟨by rw [words];exact hdr,by rw [same];exact data⟩,by rw [same];exact info⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [words]
  · exact h.capacity
  · exact h.start
  · exact h.count
  · exact h.length
  · exact h.scratch
  · exact h.output

theorem slotValue (e : Entry p base s perm) (hi : i < 74)
    (_ : At p base s (store p t next (slot s i) 8 v) pc) :
    rd p (store p t next (slot s i) 8 v) (slot s i) = v :=
  storedWord e (slotGrant e hi) v

theorem slotKept (e : Entry p base s perm) (hi : i < 74) (hj : j < 74) (ne : i ≠ j)
    (_ : At p base s (store p t next (slot s i) 8 v) pc) :
    rd p (store p t next (slot s i) 8 v) (slot s j) = rd p t (slot s j) :=
  slotOther e hi hj ne

end Quic.ExpandLabel.RISCV64
