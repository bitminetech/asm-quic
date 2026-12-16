import Proofs.QuicRefLostX86Tag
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

structure Testing (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends Gate a s where
  pc : s.rip = addr (buffers a).entry off
  value : s.regs.rax = (tag a).toBitVec.setWidth 64

theorem compare2 (v : UInt8) (f : Flags) :
    (Flags.sub .d (v.toBitVec.setWidth 64 &&& 0xffffffff) 2 f).zf =
      decide (v = 2) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare1 (v : UInt8) (f : Flags) :
    (Flags.sub .d (v.toBitVec.setWidth 64 &&& 0xffffffff) 1 f).zf =
      decide (v = 1) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare3 (v : UInt8) (f : Flags) :
    (Flags.sub .b (v.toBitVec.setWidth 64 &&& 255) 3 f).zf =
      decide (v = 3) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare5 (v : UInt8) (f : Flags) :
    (Flags.sub .b (v.toBitVec.setWidth 64 &&& 255) 5 f).zf =
      decide (v = 5) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare6 (v : UInt8) (f : Flags) :
    (Flags.sub .b (v.toBitVec.setWidth 64 &&& 255) 6 f).zf =
      decide (v = 6) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare9 (v : UInt8) (f : Flags) :
    (Flags.sub .b (v.toBitVec.setWidth 64 &&& 255) 9 f).zf =
      decide (v = 9) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare4 (v : UInt8) (f : Flags) :
    (Flags.sub .b (v.toBitVec.setWidth 64 &&& 255) 4 f).zf =
      decide (v = 4) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare7 (v : UInt8) (f : Flags) :
    (Flags.sub .b (v.toBitVec.setWidth 64 &&& 255) 7 f).zf =
      decide (v = 7) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare8 (v : UInt8) (f : Flags) :
    (Flags.sub .b (v.toBitVec.setWidth 64 &&& 255) 8 f).zf =
      decide (v = 8) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

end Quic.RefLost.X86_64
