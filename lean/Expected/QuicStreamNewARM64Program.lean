import Expected.QuicStreamNewLinked
import Expected.QuicHeapFreeARM64

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamNew.Registered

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
    | 0 => [(.write, s.sp - 112, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 9 => [(.read, reg s 27 + 928, 8)]
    | 14 => [(.write, s.sp + 96, 8)]
    | 19 => [(.read, reg s 21, 8)]
    | 21 => [(.read, s.sp + 104, 8)]
    | 24 => [(.write, s.sp + 96, 8)]
    | 29 => [(.read, s.sp + 104, 8)]
    | 30 => [(.write, reg s 22 + 8, 8)]
    | 31 => [(.read, reg s 19, 4)]
    | 32 => [(.write, reg s 22 + 16, 8)]
    | 33 => [(.read, reg s 21 + 8, 16)]
    | 34 => [(.write, reg s 22 + 32, 16)]
    | 38 => [(.write, reg s 22 + 48, 8)]
    | 40 => [(.write, reg s 22 + 328, 8)]
    | 41 => [(.read, reg s 27 + 128, 8)]
    | 42 => [(.write, reg s 22 + 336, 8)]
    | 43 => [(.read, reg s 19 + 2064, 8)]
    | 44 => [(.read, reg s 19 + 2072, 8)]
    | 46 => [(.write, reg s 22 + 120, 8)]
    | 47 => [(.read, reg s 19 + 2184, 8)]
    | 48 => [(.write, reg s 22 + 24, 8)]
    | 50 => [(.write, s.sp + 96, 8)]
    | 55 => [(.read, s.sp + 104, 8)]
    | 56 => [(.write, reg s 19 + 2184, 8)]
    | 58 => [(.read, s.sp + 80, 16)]
    | 59 => [(.read, s.sp + 64, 16)]
    | 60 => [(.read, s.sp + 48, 16)]
    | 61 => [(.read, s.sp + 32, 16)]
    | 62 => [(.read, s.sp + 16, 16)]
    | 63 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.StreamNew.ARM64
