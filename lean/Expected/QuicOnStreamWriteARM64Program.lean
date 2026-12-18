import Expected.QuicOnStreamWriteLinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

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
    | 11 => [(.read, s.sp + 64, 8)]
    | 14 => [(.read, reg s 20 + 48, 8)]
    | 18 => [(.read, reg s 23 + 24, 8)]
    | 20 => [(.read, reg s 20 + 96, 8)]
    | 25 => [(.read, reg s 20 + 88, 8)]
    | 28 => [(.read, reg s 19 + 144, 8)]
    | 32 => [(.write, s.sp + 80, 8)]
    | 37 => [(.read, s.sp + 88, 8)]
    | 41 => [(.write, reg s 22, 8)]
    | 42 => [(.write, reg s 22 + 8, 8)]
    | 45 => [(.write, s.sp + 80, 8)]
    | 48 => [(.read, reg s 20 + 80, 8)]
    | 51 => [(.write, reg s 9, 8)]
    | 53 => [(.write, reg s 20 + 72, 8)]
    | 54 => [(.read, reg s 20 + 96, 8)]
    | 55 => [(.write, reg s 20 + 88, 8)]
    | 56 => [(.write, reg s 20 + 80, 8)]
    | 57 => [(.read, reg s 20 + 96, 8)]
    | 59 => [(.write, reg s 20 + 96, 8)]
    | 64 => [(.write, reg s 2, 8)]
    | 67 => [(.read, s.sp + 48, 16)]
    | 68 => [(.read, s.sp + 32, 16)]
    | 69 => [(.read, s.sp + 16, 16)]
    | 70 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.OnStreamWrite.ARM64
