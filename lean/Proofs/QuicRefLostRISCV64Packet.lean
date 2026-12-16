import Proofs.QuicRefAckedPayload
import Proofs.QuicRefLostRISCV64FlagPath
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




open Quic.RangesAdd (readWord)
open Quic.HeapAlloc (readLE)

open Quic.RefAcked.Registered (maskSix shiftSix flagBit)

def packet (a : Invocation) :=
  lossRequest (arena a a.initial) (input a).toNat

def dataLength (a : Invocation) :=
  BitVec.ofNat 64 (readLE (arena a a.initial) ((input a).toNat + 14) 2)

theorem packet_stop (a : Invocation) :
    (packet a).stop = (packet a).first + dataLength a := rfl

def packedStart (a : Invocation) :=
  readWord (arena a a.initial) ((input a).toNat+8)

def rawFin (a : Invocation) :=
  arena a a.initial ((input a).toNat+1)

theorem Live.start (h : Live a s) (e : Loaded l a) :
    mappedBytes (mapping a s) (frameRef a + 8) 8 = packedStart a := by
  have fit := ref_fit a
  have room : (input a).toNat + 8 + 8 ≤ (buffers a).extent := by omega
  unfold frameRef packedStart
  erw [field_pos (buffers a) (input a) 8]
  apply BitVec.eq_of_toNat_eq
  obtain ⟨pos,field⟩ := frame_field e (h.view e) room (by decide)
  rw [mapped_readLE _ _ _ _ pos,field,StreamAdvance.wordNat]

theorem Live.length (h : Live a s) (e : Loaded l a) :
    (mappedBytes (mapping a s) (frameRef a + 14) 2).setWidth 64 = dataLength a := by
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

theorem Live.fin (h : Live a s) (e : Loaded l a) :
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
    (packedStart a <<< (16 : Nat)) >>> (16 : Nat) = (packet a).first :=
  shiftSix _ _

theorem packed_fin (a : Invocation) :
    (rawFin a).toBitVec.setWidth 64 &&& 1 = (packet a).fin := flagBit _

end Quic.RefLost.RISCV64
