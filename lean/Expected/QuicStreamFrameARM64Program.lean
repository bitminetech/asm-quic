import Expected.QuicStreamFrameLinked
import Expected.QuicHeapFreeARM64

namespace Quic.StreamFrame.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFrame.Registered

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

def observe (base : Address) (site : Nat) (s : State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => [(.write, s.sp - 96, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 14 => [(.read, reg s 22 + 32, 8)]
    | 18 => [(.write, s.sp + 112, 8)]
    | 25 => [(.read, s.sp + 120, 8)]
    | 27 => [(.read, reg s 22, 8)]
    | 30 => [(.read, reg s 22 + 8, 16)]
    | 34 => [(.write, s.sp, 8)]
    | 45 => [(.read, s.sp + 8, 8)]
    | 46 => [(.read, s.sp + 24, 8)]
    | 49 => [(.read, reg s 22 + 48, 16)]
    | 52 => [(.read, reg s 22 + 8, 16)]
    | 58 => [(.write, s.sp + 56, 8)]
    | 59 => [(.write, s.sp + 40, 8)]
    | 63 => [(.write, s.sp + 104, 16)]
    | 67 => [(.read, reg s 22, 8)]
    | 68 => [(.write, s.sp + 80, 16)]
    | 69 => [(.read, reg s 27, 8)]
    | 70 => [(.write, s.sp + 96, 8)]
    | 78 => [(.read, reg s 22 + 56, 8)]
    | 80 => [(.read, s.sp + 56, 8)]
    | 83 => [(.write, reg s 21, 1)]
    | 85 => [(.read, s.sp + 8, 8)]
    | 86 => [(.read, reg s 11, 1)]
    | 87 => [(.write, reg s 21, 1)]
    | 91 => [(.read, s.sp + 24, 8)]
    | 92 => [(.read, reg s 11, 1)]
    | 93 => [(.write, reg s 21, 1)]
    | 96 => [(.read, s.sp + 48, 1)]
    | 97 => [(.write, reg s 21, 1)]
    | 98 => [(.read, s.sp + 49, 1)]
    | 99 => [(.write, reg s 21 + 1, 1)]
    | 101 => [(.write, s.sp + 64, 1)]
    | 102 => [(.write, s.sp + 65, 1)]
    | 103 => [(.read, reg s 20, 4)]
    | 104 => [(.write, s.sp + 66, 2)]
    | 105 => [(.read, reg s 22 + 24, 4)]
    | 106 => [(.write, s.sp + 68, 4)]
    | 107 => [(.read, reg s 22, 8)]
    | 109 => [(.write, s.sp + 72, 8)]
    | 115 => [(.write, reg s 25, 16)]
    | 117 => [(.write, reg s 25, 16)]
    | 124 => [(.read, s.sp + 80, 16)]
    | 125 => [(.read, s.sp + 64, 16)]
    | 126 => [(.read, s.sp + 48, 16)]
    | 127 => [(.read, s.sp + 32, 16)]
    | 128 => [(.read, s.sp + 16, 16)]
    | 129 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.StreamFrame.ARM64
