import Proofs.QuicRefAckedPayload
import Proofs.QuicRefLostARM64FlagPath
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




open Quic.RangesAdd (readWord)
open Quic.HeapAlloc (readLE)

open Quic.RefAcked.Registered (maskSix shiftSix flagBit)

def packet (a : Invocation os) :=
  lossRequest (arena a a.initial) (input a).toNat

def dataLength (a : Invocation os) :=
  BitVec.ofNat 64 (readLE (arena a a.initial) ((input a).toNat + 14) 2)

theorem packet_stop (a : Invocation os) :
    (packet a).stop = (packet a).first + dataLength a := rfl

def packedStart (a : Invocation os) :=
  readWord (arena a a.initial) ((input a).toNat+8)

def rawFin (a : Invocation os) :=
  arena a a.initial ((input a).toNat+1)

theorem Live.start (h : Live a s) (e : Loaded l a) :
    s.mem.read64 (frameRef a + 8) = packedStart a := by
  have fit := ref_fit a
  have room : (input a).toNat + 8 + 8 ≤ (buffers a).extent := by omega
  unfold frameRef packedStart
  erw [field_pos (buffers a) (input a) 8]
  apply BitVec.eq_of_toNat_eq
  rw [read_arena s.mem e.geometry.stateValid room,StreamAdvance.wordNat]
  exact StreamDrop.readLE_agree fun j hj => h.view e _ (by omega)

theorem Live.length (h : Live a s) (e : Loaded l a) :
    (s.mem.read16 (frameRef a + 14)).setWidth 64 = dataLength a := by
  have fit := ref_fit a
  have room : (input a).toNat + 14 + 2 ≤ (buffers a).extent := by omega
  obtain ⟨pos,field⟩ := frame_field e (h.view e) room (by decide)
  unfold frameRef
  erw [field_pos (buffers a) (input a) 14]
  let v := (buffers a).state + BitVec.ofNat 64 ((input a).toNat + 14)
  have bound := StreamDropRx.readLE_bound (arena a a.initial) ((input a).toNat+14) 2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,le16 s.mem v pos,field]
  change _ = (BitVec.ofNat 64 (readLE (arena a a.initial) ((input a).toNat+14) 2)).toNat
  rw [BitVec.toNat_ofNat]

theorem Live.fin (h : Live a s) (e : Loaded l a) :
    s.mem.read8 (frameRef a + 1) = (rawFin a).toBitVec := by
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
  rw [bytes_address]

theorem packed_start (a : Invocation os) :
    packedStart a &&& 0xffffffffffff = (packet a).first :=
  maskSix _ _

theorem packed_fin (a : Invocation os) :
    (rawFin a).toBitVec.setWidth 64 &&& 1 = (packet a).fin := flagBit _

end Quic.RefLost.ARM64
