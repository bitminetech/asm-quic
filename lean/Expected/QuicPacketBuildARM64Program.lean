import Expected.QuicPacketBuildLinked
import Expected.QuicHeapFreeARM64

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered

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
    | 0 => [(.write, s.sp - 128, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 9 => [(.read, reg s 1, 8)]
    | 11 => [(.read, reg s 1 + 8, 8)]
    | 12 => [(.read, reg s 1 + 16, 8)]
    | 15 => [(.write, s.sp + 144, 8)]
    | 19 => [(.read, s.sp + 152, 8)]
    | 24 => [(.write, s.sp + 160, 8)]
    | 27 => [(.write, reg s 23, 8)]
    | 29 => [(.write, reg s 23 + 32, 8)]
    | 30 => [(.read, reg s 26 + 8, 8)]
    | 31 => [(.write, reg s 23 + 24, 8)]
    | 37 => [(.write, reg s 24, 4)]
    | 39 => [(.write, reg s 24, 1)]
    | 40 => [(.read, reg s 19 + 104, 8)]
    | 41 => [(.write, reg s 24, 1)]
    | 45 => [(.read, reg s 1, 1)]
    | 46 => [(.write, reg s 0, 1)]
    | 50 => [(.write, reg s 0, 1)]
    | 51 => [(.read, reg s 19 + 96, 8)]
    | 52 => [(.write, reg s 0, 8)]
    | 55 => [(.read, reg s 19 + 16, 8)]
    | 56 => [(.read, reg s 19 + 336, 8)]
    | 65 => [(.write, s.sp, 8)]
    | 67 => [(.write, s.sp + 8, 8)]
    | 68 => [(.write, s.sp + 32, 8)]
    | 75 => [(.read, s.sp + 32, 8)]
    | 77 => [(.read, s.sp + 16, 8)]
    | 79 => [(.read, reg s 1, 1)]
    | 80 => [(.write, reg s 0, 1)]
    | 85 => [(.read, reg s 19 + 328, 8)]
    | 89 => [(.read, reg s 1, 1)]
    | 90 => [(.write, reg s 0, 1)]
    | 95 => [(.write, reg s 23 + 56, 8)]
    | 98 => [(.read, reg s 19 + 1992, 8)]
    | 101 => [(.write, reg s 24, 1)]
    | 102 => [(.read, reg s 19 + 104, 8)]
    | 106 => [(.read, reg s 1, 1)]
    | 107 => [(.write, reg s 0, 1)]
    | 111 => [(.read, reg s 23 + 24, 8)]
    | 113 => [(.write, reg s 24, 4)]
    | 115 => [(.write, reg s 23 + 8, 8)]
    | 119 => [(.write, s.sp, 16)]
    | 121 => [(.write, s.sp + 16, 8)]
    | 127 => [(.read, s.sp + 24, 8)]
    | 129 => [(.write, reg s 23 + 16, 8)]
    | 130 => [(.read, reg s 26 + 8, 8)]
    | 132 => [(.write, reg s 26 + 8, 8)]
    | 135 => [(.read, s.sp + 80, 16)]
    | 136 => [(.read, s.sp + 64, 16)]
    | 137 => [(.read, s.sp + 48, 16)]
    | 138 => [(.read, s.sp + 32, 16)]
    | 139 => [(.read, s.sp + 16, 16)]
    | 140 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.PacketBuild.ARM64
