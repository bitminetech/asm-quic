import Expected.QuicFrameAckLinked
import Expected.QuicHeapFreeARM64

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameAck.Registered

abbrev reg := Quic.HeapFree.ARM64.reg
abbrev bytes := Quic.HeapFree.ARM64.bytes

def words : List (BitVec 32) :=
  armSites.map fun i =>
    armImage[i + 3]!.toBitVec ++ armImage[i + 2]!.toBitVec ++
      armImage[i + 1]!.toBitVec ++ armImage[i]!.toBitVec

def program (base : Address) : Program := Program.ofWords base words

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := base + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observe (base : Address) (site : Nat) (s : Arm64.State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => [(.write, s.sp - 224, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 9 => [(.read, reg s 1, 16)]
    | 11 => [(.read, reg s 1 + 16, 16)]
    | 12 => [(.write, reg s 28 + 96, 16)]
    | 13 => [(.read, reg s 1 + 32, 8)]
    | 15 => [(.write, s.sp + 208, 16)]
    | 22 => [(.read, s.sp + 216, 8)]
    | 23 => [(.read, reg s 28 + 88, 8)]
    | 26 => [(.write, s.sp + 160, 8)]
    | 30 => [(.read, s.sp + 168, 8)]
    | 32 => [(.read, reg s 0 + 8, 8)]
    | 33 => [(.read, reg s 28 + 64, 8)]
    | 36 => [(.read, reg s 28 + 80, 8)]
    | 37 => [(.read, reg s 28 + 72, 8)]
    | 38 => [(.read, reg s 19 + 2088, 8)]
    | 43 => [(.write, reg s 28 + 88, 8)]
    | 48 => [(.write, s.sp + 128, 8)]
    | 53 => [(.write, s.sp + 104, 8)]
    | 56 => [(.read, reg s 0 + reg s 5, 1)]
    | 57 => [(.write, reg s 4 + reg s 5, 1)]
    | 66 => [(.read, s.sp + 112, 16)]
    | 67 => [(.read, s.sp + 128, 8)]
    | 74 => [(.read, reg s 28 + 64, 8)]
    | 78 => [(.write, reg s 23, 16)]
    | 85 => [(.write, s.sp + 144, 8)]
    | 90 => [(.write, s.sp + 112, 8)]
    | 93 => [(.read, reg s 0 + reg s 5, 1)]
    | 94 => [(.write, reg s 4 + reg s 5, 1)]
    | 103 => [(.read, s.sp + 136, 16)]
    | 109 => [(.read, s.sp + 120, 16)]
    | 120 => [(.write, reg s 13, 16)]
    | 124 => [(.read, reg s 28 + 96, 8)]
    | 127 => [(.read, s.sp + 216, 8)]
    | 130 => [(.write, s.sp + 96, 16)]
    | 135 => [(.read, s.sp + 216, 8)]
    | 136 => [(.read, s.sp + 136, 8)]
    | 140 => [(.write, reg s 1, 16)]
    | 141 => [(.read, reg s 28 + 88, 8)]
    | 142 => [(.write, reg s 1 + 16, 16)]
    | 151 => [(.read, s.sp + 216, 8)]
    | 156 => [(.read, s.sp + 208, 8)]
    | 157 => [(.write, reg s 10, 16)]
    | 159 => [(.read, s.sp + 80, 16)]
    | 160 => [(.read, s.sp + 64, 16)]
    | 161 => [(.read, s.sp + 48, 16)]
    | 162 => [(.read, s.sp + 32, 16)]
    | 163 => [(.read, s.sp + 16, 16)]
    | 164 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.FrameAck.ARM64
