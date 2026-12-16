import Proofs.QuicRecordGoneRecords
import Proofs.QuicRecordGoneX86CountRun
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def frames (a : Invocation os) := frameCalls (arena a a.initial) (req a)
def left (a : Invocation os) (i : Nat) := BitVec.ofNat 64 ((frames a).length - i)
def offsetWord (a : Invocation os) (i : Nat) := frameOffset (req a) i
def framePtr (a : Invocation os) (i : Nat) := (buffers a).state + offsetWord a i

theorem left_init (a : Invocation os) : left a 0 = (packed a >>> (32 : Nat)) &&& 255 :=
  (frame_bits (arena a a.initial) (req a)).symm

theorem ptr_init (a : Invocation os) : recordPtr a + 24 = framePtr a 0 := by
  have recNat : (record a).toNat = (req a).record := record_nat _ _
  change (buffers a).state + record a + 24 = _
  rw [framePtr,offsetWord,more_frame,← recNat,BitVec.ofNat_toNat,BitVec.setWidth_eq,
    BitVec.add_assoc]
  simp

theorem ptr_inc (a : Invocation os) (i : Nat) : framePtr a i + 16 = framePtr a (i+1) := by
  rw [framePtr,BitVec.add_assoc,offsetWord,next_frame];rfl

theorem left_end (a : Invocation os) {i : Nat} (h : i ≤ (frames a).length) :
    left a i = 0 ↔ i = (frames a).length := left_nonzero a.input.valid h

theorem ack_mode (a : Invocation os) : acked a = 0 ↔ (req a).acknowledged = false :=
  ack_zero a.input

structure Cursor (a : Invocation os) (s : Cpu) (i off : Nat) : Prop extends Control a s where
  pc : AtSite a s off
  base : s.regs.r15 = (buffers a).state
  recPtr : s.regs.rbp = (recordPtr a)
  connPtr : s.regs.rbx = conn a
  ack : s.regs.r12 = (acked a)
  cursor : getLocal (buffers a) s.mem 0 = offsetWord a i
  remaining : s.mem.readSize .q (frame (buffers a) + 8) = left a i

def Accounted (a : Invocation os) (s : Cpu) :=
  Ledger a s 156 (account (arena a a.initial) (req a))

theorem active_count (a : Invocation os) (hit : eliciting (arena a a.initial) (req a) = true) :
    counted a = account (arena a a.initial) (req a) := by
  rw [account_result,if_pos hit]

end Quic.RecordGone.X86_64