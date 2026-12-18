import Expected.QuicDerTimeLinked
import Expected.QuicHeapFreeARM64

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DerTime.Registered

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
    | 0 => [(.write, s.sp - 160, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 8 => [(.read, reg s 1, 8)]
    | 9 => [(.read, reg s 1 + 8, 16)]
    | 24 => [(.read, reg s 9 - 1, 1)]
    | 29 => [(.read, reg s 19, 1)]
    | 30 => [(.write, s.sp + 104, 1)]
    | 31 => [(.read, reg s 19 + 1, 1)]
    | 32 => [(.write, s.sp + 105, 1)]
    | 35 => [(.read, reg s 19 + 2, 1)]
    | 36 => [(.write, s.sp + 106, 1)]
    | 37 => [(.read, reg s 19 + 3, 1)]
    | 38 => [(.write, s.sp + 107, 1)]
    | 39 => [(.write, s.sp + 96, 8)]
    | 49 => [(.read, s.sp + 112, 8)]
    | 59 => [(.read, s.sp + 120, 16)]
    | 80 => [(.read, s.sp + 136, 16)]
    | 81 => [(.read, s.sp + 152, 8)]
    | 136 => [(.write, reg s 24, 16)]
    | 138 => [(.read, s.sp + 80, 16)]
    | 139 => [(.read, s.sp + 64, 16)]
    | 140 => [(.read, s.sp + 48, 16)]
    | 141 => [(.read, s.sp + 32, 16)]
    | 142 => [(.read, s.sp + 16, 16)]
    | 143 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.DerTime.ARM64
