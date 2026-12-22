import Expected.QuicKeyUpdateLinked
import Expected.QuicHeapFreeARM64

namespace Quic.KeyUpdate.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.KeyUpdate.Registered

abbrev reg := Quic.HeapFree.ARM64.reg
abbrev bytes := Quic.HeapFree.ARM64.bytes

def words : List (BitVec 32) :=
  armSites.map fun i =>
    armImage[i + 3]!.toBitVec ++ armImage[i + 2]!.toBitVec ++
      armImage[i + 1]!.toBitVec ++ armImage[i]!.toBitVec

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := base + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observe (base : Address) (site : Nat) (s : State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => [(.write, s.sp - 112, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 12 => [(.write, s.sp + 128, 8)]
    | 14 => [(.write, s.sp + 136, 8)]
    | 20 => [(.read, s.sp + 136, 8)]
    | 22 => [(.read, s.sp + 128, 8)]
    | 25 => [(.read, reg s 1, 8)]
    | 26 => [(.write, reg s 0, 8)]
    | 30 => [(.read, reg s 1, 1)]
    | 31 => [(.write, reg s 0, 1)]
    | 37 => [(.write, s.sp + 128, 8)]
    | 39 => [(.write, s.sp + 136, 8)]
    | 45 => [(.read, s.sp + 136, 8)]
    | 47 => [(.read, s.sp + 128, 8)]
    | 50 => [(.read, reg s 1, 8)]
    | 51 => [(.write, reg s 0, 8)]
    | 55 => [(.read, reg s 1, 1)]
    | 56 => [(.write, reg s 0, 1)]
    | 73 => [(.write, s.sp + 128, 8)]
    | 75 => [(.write, s.sp + 136, 8)]
    | 81 => [(.read, s.sp + 136, 8)]
    | 83 => [(.read, s.sp + 128, 8)]
    | 86 => [(.read, reg s 1, 8)]
    | 87 => [(.write, reg s 0, 8)]
    | 91 => [(.read, reg s 1, 1)]
    | 92 => [(.write, reg s 0, 1)]
    | 98 => [(.read, reg s 19 + 16, 8)]
    | 104 => [(.read, reg s 21 + 352, 16)]
    | 105 => [(.write, s.sp, 16)]
    | 109 => [(.read, s.sp, 16)]
    | 110 => [(.write, reg s 21 + 352, 16)]
    | 112 => [(.read, reg s 19 + 1992, 8)]
    | 114 => [(.write, reg s 19 + 1992, 8)]
    | 115 => [(.write, reg s 19 + 2016, 8)]
    | 117 => [(.write, reg s 19 + 2000, 8)]
    | 119 => [(.read, s.sp + 80, 16)]
    | 120 => [(.read, s.sp + 64, 16)]
    | 121 => [(.read, s.sp + 48, 16)]
    | 122 => [(.read, s.sp + 32, 16)]
    | 123 => [(.read, s.sp + 16, 16)]
    | 124 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.KeyUpdate.ARM64
