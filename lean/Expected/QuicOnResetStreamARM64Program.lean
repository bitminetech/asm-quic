import Expected.QuicOnResetStreamLinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered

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
    | 11 => [(.read, reg s 20 + 8, 8)]
    | 14 => [(.read, reg s 22 + 48, 8)]
    | 17 => [(.read, reg s 21, 8)]
    | 24 => [(.read, reg s 20, 8)]
    | 26 => [(.read, reg s 21 + 16, 16)]
    | 27 => [(.write, reg s 22 + 56, 8)]
    | 28 => [(.read, reg s 22 + 312, 8)]
    | 30 => [(.read, reg s 23 + 2144, 8)]
    | 32 => [(.write, reg s 23 + 2144, 8)]
    | 33 => [(.write, reg s 22 + 312, 8)]
    | 34 => [(.read, reg s 22 + 48, 8)]
    | 38 => [(.write, reg s 22 + 48, 8)]
    | 42 => [(.read, s.sp + 80, 16)]
    | 43 => [(.read, s.sp + 64, 16)]
    | 44 => [(.read, s.sp + 48, 16)]
    | 45 => [(.read, s.sp + 32, 16)]
    | 46 => [(.read, s.sp + 16, 16)]
    | 47 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.OnResetStream.ARM64
