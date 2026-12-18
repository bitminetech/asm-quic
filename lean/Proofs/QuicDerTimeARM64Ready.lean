import Proofs.QuicDerTimeARM64Loop

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Live (a : Invocation os) (s : State) (off : Nat) : Prop where
  atPC : At a s off
  stack : s.sp = frameBase a.b
  bank : Bank a (bytes s.mem)
  out : reg s 24 = a.b.output
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18

structure Header (a : Invocation os) (s : State) : Prop where
  active : Live a s 48
  pos : reg s 19 = a.b.cursor
  tag : reg s 23 = BitVec.ofNat 64 a.input.tag.toNat
  len : reg s 10 = BitVec.ofNat 64 a.input.content.length

open Quic.HeapAlloc.Registered (inside_offset offset_nat)

theorem headerCell (e : Loaded load a) (i : Nat) (h : i < 3) :
    inside a.b.input (a.b.tlv + BitVec.ofNat 64 (i*8)) 8 ∧
    (a.b.tlv + BitVec.ofNat 64 (i*8)).toNat % 8 = 0 := by
  have fit : i*8 + 8 ≤ a.b.input.size := by change _ ≤ 24; omega
  constructor
  · exact inside_offset e.geometry.event fit (by decide)
  · have eq : (a.b.tlv + BitVec.ofNat 64 (i*8)).toNat = a.b.tlv.toNat + i*8 :=
      offset_nat e.geometry.event fit (by decide)
    rw [eq]
    have := e.geometry.tlvAlign
    omega

theorem tlvCells (e : Loaded load a) :
    inside a.b.input a.b.tlv 8 ∧ inside a.b.input (a.b.tlv+8) 8 ∧
    inside a.b.input (a.b.tlv+16) 8 := by
  have z : inside a.b.input (a.b.tlv+0#64) 8 := (headerCell e 0 (by decide)).1
  rw [BitVec.add_zero] at z
  exact ⟨z,(headerCell e 1 (by decide)).1,(headerCell e 2 (by decide)).1⟩


end Quic.DerTime.ARM64
