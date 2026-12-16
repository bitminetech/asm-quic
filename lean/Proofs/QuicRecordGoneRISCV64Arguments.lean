import Proofs.QuicRecordGoneAdmission
import Proofs.QuicRecordGoneRISCV64Dispatch
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


open Quic.RangesAdd (readWord)

theorem local_read (g : Geometry .linuxRV p) (m : Bytes) {j : Nat}
    (fit : j+8 ≤ 32) :
    readWord m ((p.arg .linuxRV).toNat+j) = getLocal p m j := by
  have valid : (Region.mk (p.arg .linuxRV) 32).Valid := Nat.le_trans g.arg_area.2 g.write_valid
  have eq : p.arg .linuxRV + BitVec.ofNat 64 j = localWord p j := by
    rw [local_arg];unfold localWord slot
    rw [Nat.add_zero,BitVec.add_assoc,BitVec.ofNat_add]
  have pos : (localWord p j).toNat = (p.arg .linuxRV).toNat+j := by
    rw [← eq]
    exact offset_nat valid fit (by decide : 0 < 8)
  rw [← pos]
  rfl

variable {i : Nat} {f : FrameCall} {d : Children l}

theorem FrameStart.reference {k : Site} (h : FrameStart a k s i) (e : Loaded l a)
    (atIndex : (frames a)[i]? = some f) :
    readWord (bytes a s) ((buffers a).arg .linuxRV).toNat = BitVec.ofNat 64 f.reference := by
  have first := local_read e.geometry (bytes a s) (j := 0) (by decide)
  rw [Nat.add_zero] at first
  rw [first,h.first,(get_frame _ _ atIndex).2.2.1]
  rfl

theorem FrameStart.requestLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (atIndex : (frames a)[i]? = some f) :
    RefLost.requestAt (bytes a s) ((buffers a).arg .linuxRV).toNat = f.lost := by
  have facts := get_frame _ _ atIndex
  have link : (conn a).toNat = f.connection := (conn_nat _ _).trans facts.1.symm
  have index : (pn a).toNat = f.space := (index_eq _ _).trans facts.2.1.symm
  obtain ⟨second,third⟩ := h.extra rfl
  unfold RefLost.requestAt FrameCall.lost
  rw [h.reference e atIndex,local_read e.geometry _ (j := 8) (by decide),
    local_read e.geometry _ (j := 16) (by decide),second,third,
    ← link,← index,BitVec.ofNat_toNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.setWidth_eq]

end Quic.RecordGone.RISCV64