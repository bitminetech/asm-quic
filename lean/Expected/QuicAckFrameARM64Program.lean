import Expected.QuicAckFrameLinked
import Expected.QuicHeapFreeARM64

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.AckFrame.Registered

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
    | 10 => [(.read, reg s 1, 8)]
    | 15 => [(.read, reg s 0 + 72, 8)]
    | 23 => [(.write, reg s 0, 1)]
    | 24 => [(.read, reg s 21 + 8, 8)]
    | 25 => [(.write, s.sp, 8)]
    | 27 => [(.write, s.sp + 8, 8)]
    | 28 => [(.write, s.sp + 32, 8)]
    | 35 => [(.read, s.sp + 32, 8)]
    | 37 => [(.read, s.sp + 16, 8)]
    | 39 => [(.read, reg s 1, 1)]
    | 40 => [(.write, reg s 0, 1)]
    | 44 => [(.read, reg s 20 + 16, 8)]
    | 47 => [(.read, reg s 20 + 8, 8)]
    | 48 => [(.read, reg s 21 - 48, 8)]
    | 55 => [(.write, s.sp, 8)]
    | 57 => [(.write, s.sp + 8, 8)]
    | 58 => [(.write, s.sp + 32, 8)]
    | 65 => [(.read, s.sp + 32, 8)]
    | 67 => [(.read, s.sp + 16, 8)]
    | 69 => [(.read, reg s 1, 1)]
    | 70 => [(.write, reg s 0, 1)]
    | 74 => [(.write, s.sp, 8)]
    | 76 => [(.write, s.sp + 8, 8)]
    | 77 => [(.write, s.sp + 32, 8)]
    | 84 => [(.read, s.sp + 32, 8)]
    | 86 => [(.read, s.sp + 16, 8)]
    | 88 => [(.read, reg s 1, 1)]
    | 89 => [(.write, reg s 0, 1)]
    | 92 => [(.read, reg s 21, 16)]
    | 94 => [(.write, s.sp, 8)]
    | 96 => [(.write, s.sp + 8, 8)]
    | 97 => [(.write, s.sp + 32, 8)]
    | 104 => [(.read, s.sp + 32, 8)]
    | 106 => [(.read, s.sp + 16, 8)]
    | 108 => [(.read, reg s 1, 1)]
    | 109 => [(.write, reg s 0, 1)]
    | 113 => [(.read, reg s 21, 8)]
    | 114 => [(.read, reg s 21, 16)]
    | 118 => [(.write, s.sp, 8)]
    | 120 => [(.write, s.sp + 8, 8)]
    | 121 => [(.write, s.sp + 32, 8)]
    | 128 => [(.read, s.sp + 32, 8)]
    | 130 => [(.read, s.sp + 16, 8)]
    | 132 => [(.read, reg s 1, 1)]
    | 133 => [(.write, reg s 0, 1)]
    | 137 => [(.write, s.sp, 8)]
    | 139 => [(.write, s.sp + 8, 8)]
    | 140 => [(.write, s.sp + 32, 8)]
    | 147 => [(.read, s.sp + 32, 8)]
    | 149 => [(.read, s.sp + 16, 8)]
    | 151 => [(.read, reg s 1, 1)]
    | 152 => [(.write, reg s 0, 1)]
    | 160 => [(.write, reg s 22, 8)]
    | 163 => [(.read, s.sp + 48, 16)]
    | 164 => [(.read, s.sp + 32, 16)]
    | 165 => [(.read, s.sp + 16, 16)]
    | 166 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.AckFrame.ARM64
