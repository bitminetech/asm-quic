import Proofs.QuicRefAckedPayload
import Proofs.QuicRefAckedRISCV64Marked
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




open Quic.RangesAdd (readWord)
open Quic.HeapAlloc (readLE)

def packet (a : Invocation) :=
  streamRequest (arena a a.initial) (input a).toNat (answer a).toNat

def packedStart (a : Invocation) :=
  readWord (arena a a.initial) ((input a).toNat+8)

def rawFin (a : Invocation) :=
  arena a a.initial ((input a).toNat+1)

theorem Selected.view (h : Selected a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  h.stack.state e.geometry

theorem Selected.start (h : Selected a s) (e : Loaded l a) :
    mappedBytes (mapping a s) (frameRef a + 8) 8 = packedStart a := by
  have fit := ref_fit a
  have room : (input a).toNat + 8 + 8 ≤ (buffers a).extent := by omega
  unfold frameRef packedStart
  erw [field_pos (buffers a) (input a) 8]
  apply BitVec.eq_of_toNat_eq
  obtain ⟨pos,field⟩ := frame_field e (h.view e) room (by decide)
  rw [mapped_readLE _ _ _ _ pos,field,StreamAdvance.wordNat]

theorem Selected.length (h : Selected a s) (e : Loaded l a) :
    (mappedBytes (mapping a s) (frameRef a + 14) 2).setWidth 64 = (packet a).length := by
  have fit := ref_fit a
  have room : (input a).toNat + 14 + 2 ≤ (buffers a).extent := by omega
  obtain ⟨pos,field⟩ := frame_field e (h.view e) room (by decide)
  unfold frameRef
  erw [field_pos (buffers a) (input a) 14]
  let v := (buffers a).state + BitVec.ofNat 64 ((input a).toNat + 14)
  have bound := StreamDropRx.readLE_bound (arena a a.initial) ((input a).toNat+14) 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,mapped_readLE a s v 2 pos,field]
  change _ = (BitVec.ofNat 64 (readLE (arena a a.initial) ((input a).toNat+14) 2)).toNat
  rw [BitVec.toNat_ofNat]

theorem Selected.fin (h : Selected a s) (e : Loaded l a) :
    mappedBytes (mapping a s) (frameRef a + 1) 1 = (rawFin a).toBitVec := by
  have fit := ref_fit a
  have pos : (frameRef a + 1).toNat = (buffers a).state.toNat + ((input a).toNat+1) := by
    unfold frameRef
    erw [field_pos (buffers a) (input a) 1]
    exact offset_nat e.geometry.stateValid (w := 1) (by change (input a).toNat+1+1 ≤ (buffers a).extent;omega) (by decide)
  have byte := h.view e ((input a).toNat+1) (by omega)
  unfold rawFin
  rw [← byte]
  unfold arena stateBytes
  rw [← pos]
  unfold bytes mappedBytesView
  rw [if_pos (frameRef a + 1).isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

theorem packed_start (a : Invocation) :
    (packedStart a <<< (16 : Nat)) >>> (16 : Nat) = (packet a).start :=
  shiftSix _ _

theorem packed_fin (a : Invocation) :
    (rawFin a).toBitVec.setWidth 64 &&& 1 = (packet a).fin := flagBit _

end Quic.RefAcked.RISCV64
