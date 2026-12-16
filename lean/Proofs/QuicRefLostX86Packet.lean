import Proofs.QuicRefAckedPayload
import Proofs.QuicRefLostX86FlagPath
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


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
    s.mem.readSize .q (frameRef a + 8) = packedStart a := by
  have fit := ref_fit a
  have room : (input a).toNat + 8 + 8 ≤ (buffers a).extent := by omega
  unfold frameRef packedStart
  erw [field_pos (buffers a) (input a) 8]
  apply BitVec.eq_of_toNat_eq
  rw [read_arena s.mem e.geometry.stateValid room,StreamAdvance.wordNat]
  exact StreamDrop.readLE_agree fun j hj => h.view e _ (by omega)

theorem Live.length (h : Live a s) (e : Loaded l a) :
    s.mem.readSize .w (frameRef a + 14) &&& 65535 = dataLength a := by
  have fit := ref_fit a
  have room : (input a).toNat + 14 + 2 ≤ (buffers a).extent := by omega
  obtain ⟨pos,field⟩ := frame_field e (h.view e) room (by decide)
  unfold frameRef
  erw [field_pos (buffers a) (input a) 14]
  let v := (buffers a).state + BitVec.ofNat 64 ((input a).toNat + 14)
  have bound := StreamDropRx.readLE_bound (arena a a.initial) ((input a).toNat+14) 2
  apply BitVec.eq_of_toNat_eq
  have eq : (s.mem.readSize .w v).toNat = readLE (arena a a.initial) ((input a).toNat+14) 2 :=
    (Quic.HeapFree.X86_64.readN_le s.mem v 2 (by decide) pos).1.symm.trans field
  rw [BitVec.toNat_and,eq]
  change readLE _ _ _ &&& (2^16-1) = (BitVec.ofNat 64 (readLE (arena a a.initial) ((input a).toNat+14) 2)).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ofNat]
  omega

theorem Live.fin (h : Live a s) (e : Loaded l a) :
    s.mem.read (frameRef a + 1) = (rawFin a).toBitVec := by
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
    (packedStart a <<< (16 : Nat)) >>> (16 : Nat) = (packet a).first :=
  shiftSix _ _

theorem packed_fin (a : Invocation os) :
    (rawFin a).toBitVec.setWidth 64 &&& 1 = (packet a).fin := flagBit _

end Quic.RefLost.X86_64
