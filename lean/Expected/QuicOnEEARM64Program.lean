import Expected.QuicOnEELinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnEE.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnEE.Registered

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
    | 14 => [(.write, s.sp + 24, 8)]
    | 15 => [(.read, reg s 0, 1)]
    | 16 => [(.write, s.sp, 1)]
    | 17 => [(.read, reg s 0 + 1, 1)]
    | 18 => [(.write, s.sp + 1, 1)]
    | 20 => [(.write, s.sp + 8, 8)]
    | 26 => [(.read, s.sp + 24, 8)]
    | 28 => [(.read, s.sp + 16, 8)]
    | 41 => [(.write, s.sp + 24, 8)]
    | 42 => [(.read, reg s 0, 1)]
    | 43 => [(.write, s.sp, 1)]
    | 44 => [(.read, reg s 0 + 1, 1)]
    | 45 => [(.write, s.sp + 1, 1)]
    | 47 => [(.write, s.sp + 8, 8)]
    | 53 => [(.read, s.sp + 24, 8)]
    | 55 => [(.read, s.sp + 16, 8)]
    | 62 => [(.write, s.sp + 24, 8)]
    | 63 => [(.read, reg s 0, 1)]
    | 64 => [(.write, s.sp, 1)]
    | 65 => [(.read, reg s 0 + 1, 1)]
    | 66 => [(.write, s.sp + 1, 1)]
    | 68 => [(.write, s.sp + 8, 8)]
    | 74 => [(.read, s.sp + 24, 8)]
    | 76 => [(.read, s.sp + 16, 8)]
    | 86 => [(.write, s.sp, 8)]
    | 95 => [(.read, reg s 0, 1)]
    | 96 => [(.write, reg s 11, 1)]
    | 103 => [(.read, s.sp + 8, 8)]
    | 127 => [(.read, s.sp + 80, 16)]
    | 128 => [(.read, s.sp + 64, 16)]
    | 129 => [(.read, s.sp + 48, 16)]
    | 130 => [(.read, s.sp + 32, 16)]
    | 131 => [(.read, s.sp + 16, 16)]
    | 132 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.OnEE.ARM64
