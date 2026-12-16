import Proofs.QuicRefAckedPayload
import Proofs.QuicRefAckedARM64Marked
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




open Quic.RangesAdd (readWord)
open Quic.HeapAlloc (readLE)

def packet (a : Invocation os) :=
  streamRequest (arena a a.initial) (input a).toNat (answer a).toNat

def packedStart (a : Invocation os) :=
  readWord (arena a a.initial) ((input a).toNat+8)

def rawFin (a : Invocation os) :=
  arena a a.initial ((input a).toNat+1)

theorem Selected.view (h : Selected a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

theorem Selected.start (h : Selected a s) (e : Loaded l a) :
    s.mem.read64 (frameRef a + 8) = packedStart a := by
  have fit := ref_fit a
  have room : (input a).toNat + 8 + 8 ≤ (buffers a).extent := by omega
  unfold frameRef packedStart
  erw [field_pos (buffers a) (input a) 8]
  apply BitVec.eq_of_toNat_eq
  rw [read_arena s.mem e.geometry.stateValid room,StreamAdvance.wordNat]
  exact StreamDrop.readLE_agree fun j hj => h.view e _ (by omega)

theorem Selected.length (h : Selected a s) (e : Loaded l a) :
    (s.mem.read16 (frameRef a + 14)).setWidth 64 = (packet a).length := by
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

theorem Selected.fin (h : Selected a s) (e : Loaded l a) :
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
    packedStart a &&& 0xffffffffffff = (packet a).start :=
  maskSix _ _

theorem packed_fin (a : Invocation os) :
    (rawFin a).toBitVec.setWidth 64 &&& 1 = (packet a).fin := flagBit _

end Quic.RefAcked.ARM64
