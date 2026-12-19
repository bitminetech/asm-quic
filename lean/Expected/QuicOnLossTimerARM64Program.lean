import Expected.QuicOnLossTimerLinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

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
    | 6 => [(.read, reg s 1, 8)]
    | 11 => [(.write, s.sp + 112, 8)]
    | 15 => [(.read, s.sp + 120, 8)]
    | 17 => [(.read, reg s 0 + 56, 8)]
    | 28 => [(.write, s.sp + 96, 16)]
    | 33 => [(.read, reg s 19 + 2192, 8)]
    | 43 => [(.write, s.sp + 112, 8)]
    | 47 => [(.read, s.sp + 120, 8)]
    | 50 => [(.read, reg s 23 + 488, 8)]
    | 54 => [(.read, reg s 19 + 72, 8)]
    | 59 => [(.write, s.sp + 96, 8)]
    | 64 => [(.read, s.sp + 104, 8)]
    | 67 => [(.read, reg s 23 + 64, 8)]
    | 84 => [(.write, s.sp + 112, 8)]
    | 88 => [(.read, s.sp + 120, 8)]
    | 90 => [(.read, reg s 0, 8)]
    | 97 => [(.write, s.sp + 112, 8)]
    | 101 => [(.read, s.sp + 120, 8)]
    | 104 => [(.read, reg s 23, 8)]
    | 106 => [(.write, reg s 23, 8)]
    | 110 => [(.write, s.sp + 96, 16)]
    | 115 => [(.read, s.sp + 112, 8)]
    | 116 => [(.write, reg s 23 + 384, 8)]
    | 117 => [(.read, reg s 19 + 2296, 8)]
    | 120 => [(.write, reg s 19 + 2296, 8)]
    | 124 => [(.read, s.sp + 48, 16)]
    | 125 => [(.read, s.sp + 32, 16)]
    | 126 => [(.read, s.sp + 16, 16)]
    | 127 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.OnLossTimer.ARM64
