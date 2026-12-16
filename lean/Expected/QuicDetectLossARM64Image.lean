import Expected.QuicStreamDropRxARM64
import Expected.QuicDetectLossImages
import Expected.QuicHeapFreeARM64

namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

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
    | 0 => [(.write, s.sp - 176, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 8 => [(.read, reg s 1, 8)]
    | 10 => [(.read, reg s 1 + 8, 8)]
    | 14 => [(.write, s.sp + 112, 8)]
    | 18 => [(.read, s.sp + 120, 8)]
    | 22 => [(.write, reg s 21 + 56, 8)]
    | 23 => [(.read, reg s 21 + 16, 8)]
    | 26 => [(.read, reg s 19 + 2256, 8)]
    | 27 => [(.read, reg s 19 + 2272, 8)]
    | 37 => [(.read, reg s 27 + 208, 8)]
    | 43 => [(.write, s.sp + 144, 16)]
    | 44 => [(.write, s.sp + 160, 8)]
    | 45 => [(.read, reg s 19 + 2216, 8)]
    | 47 => [(.read, reg s 19 + 2200, 8)]
    | 48 => [(.read, reg s 19 + 2192, 8)]
    | 51 => [(.read, reg s 9 + 16, 8)]
    | 52 => [(.read, reg s 9, 8)]
    | 54 => [(.write, s.sp + 128, 16)]
    | 55 => [(.read, reg s 19 + 2216, 8)]
    | 59 => [(.write, s.sp + 96, 8)]
    | 64 => [(.read, s.sp + 104, 8)]
    | 67 => [(.read, reg s 0 + 16, 8)]
    | 73 => [(.read, reg s 0, 8)]
    | 76 => [(.read, reg s 0 + 8, 8)]
    | 86 => [(.read, reg s 21 + 56, 8)]
    | 89 => [(.write, reg s 21 + 56, 8)]
    | 98 => [(.read, reg s 19 + 2288, 8)]
    | 101 => [(.read, s.sp + 128, 16)]
    | 104 => [(.read, reg s 9 + 8, 8)]
    | 107 => [(.read, reg s 9 + 16, 8)]
    | 113 => [(.write, s.sp + 128, 16)]
    | 114 => [(.read, s.sp + 144, 8)]
    | 117 => [(.read, s.sp + 152, 8)]
    | 121 => [(.write, s.sp + 144, 16)]
    | 123 => [(.read, s.sp + 160, 8)]
    | 126 => [(.write, s.sp + 160, 8)]
    | 129 => [(.write, s.sp + 96, 16)]
    | 130 => [(.write, s.sp + 112, 8)]
    | 136 => [(.write, s.sp + 96, 8)]
    | 141 => [(.read, s.sp + 160, 8)]
    | 149 => [(.read, s.sp + 80, 16)]
    | 150 => [(.read, s.sp + 64, 16)]
    | 151 => [(.read, s.sp + 48, 16)]
    | 152 => [(.read, s.sp + 32, 16)]
    | 153 => [(.read, s.sp + 16, 16)]
    | 154 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.DetectLoss.Machine.ARM64
