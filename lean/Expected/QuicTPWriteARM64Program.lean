import Expected.QuicTPWriteLinked
import Expected.QuicHeapFreeARM64

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.TPWrite.Registered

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
    | 11 => [(.write, s.sp + 16, 8)]
    | 13 => [(.read, reg s 20 + 80, 8)]
    | 14 => [(.write, s.sp + 24, 8)]
    | 15 => [(.write, s.sp, 16)]
    | 23 => [(.read, s.sp + 24, 8)]
    | 25 => [(.read, s.sp + 32, 8)]
    | 27 => [(.read, reg s 1, 1)]
    | 28 => [(.write, reg s 0, 1)]
    | 33 => [(.write, s.sp + 24, 8)]
    | 34 => [(.write, s.sp, 16)]
    | 42 => [(.read, s.sp + 24, 8)]
    | 44 => [(.read, s.sp + 32, 8)]
    | 46 => [(.read, reg s 1, 1)]
    | 47 => [(.write, reg s 0, 1)]
    | 51 => [(.read, reg s 20 + 104, 8)]
    | 52 => [(.write, s.sp + 24, 8)]
    | 53 => [(.write, s.sp, 16)]
    | 61 => [(.read, s.sp + 24, 8)]
    | 63 => [(.read, s.sp + 32, 8)]
    | 65 => [(.read, reg s 1, 1)]
    | 66 => [(.write, reg s 0, 1)]
    | 70 => [(.read, reg s 20 + 112, 8)]
    | 71 => [(.write, s.sp + 24, 8)]
    | 72 => [(.write, s.sp, 16)]
    | 80 => [(.read, s.sp + 24, 8)]
    | 82 => [(.read, s.sp + 32, 8)]
    | 84 => [(.read, reg s 1, 1)]
    | 85 => [(.write, reg s 0, 1)]
    | 89 => [(.read, reg s 20 + 112, 8)]
    | 90 => [(.write, s.sp + 24, 8)]
    | 91 => [(.write, s.sp, 16)]
    | 99 => [(.read, s.sp + 24, 8)]
    | 101 => [(.read, s.sp + 32, 8)]
    | 103 => [(.read, reg s 1, 1)]
    | 104 => [(.write, reg s 0, 1)]
    | 108 => [(.read, reg s 20 + 120, 8)]
    | 109 => [(.write, s.sp + 24, 8)]
    | 110 => [(.write, s.sp, 16)]
    | 118 => [(.read, s.sp + 24, 8)]
    | 120 => [(.read, s.sp + 32, 8)]
    | 122 => [(.read, reg s 1, 1)]
    | 123 => [(.write, reg s 0, 1)]
    | 127 => [(.write, reg s 0, 1)]
    | 128 => [(.write, reg s 0, 1)]
    | 130 => [(.write, reg s 0, 1)]
    | 132 => [(.write, reg s 0, 1)]
    | 136 => [(.read, reg s 1, 1)]
    | 137 => [(.write, reg s 0, 1)]
    | 140 => [(.read, reg s 19 + 16, 8)]
    | 142 => [(.write, reg s 0, 1)]
    | 143 => [(.read, reg s 19 + 232, 8)]
    | 144 => [(.write, reg s 0, 1)]
    | 147 => [(.read, reg s 1, 1)]
    | 148 => [(.write, reg s 0, 1)]
    | 153 => [(.write, reg s 21, 8)]
    | 156 => [(.read, s.sp + 48, 16)]
    | 157 => [(.read, s.sp + 32, 16)]
    | 158 => [(.read, s.sp + 16, 16)]
    | 159 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.TPWrite.ARM64
