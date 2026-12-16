import Expected.QuicStreamDropRxARM64
import Expected.QuicRecordGoneArtifact
import Expected.QuicHeapFreeARM64

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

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
    | 8 => [(.read, reg s 1, 16)]
    | 9 => [(.read, reg s 1 + 16, 8)]
    | 12 => [(.read, reg s 20 + 16, 8)]
    | 14 => [(.write, reg s 20 + 16, 8)]
    | 18 => [(.read, reg s 19 + 2224, 8)]
    | 21 => [(.write, reg s 19 + 2224, 8)]
    | 25 => [(.write, s.sp + 96, 8)]
    | 29 => [(.read, s.sp + 104, 8)]
    | 31 => [(.read, reg s 0 + 488, 8)]
    | 34 => [(.write, reg s 0 + 488, 8)]
    | 39 => [(.write, s.sp + 96, 8)]
    | 47 => [(.write, reg s 1 + 8, 16)]
    | 53 => [(.read, s.sp + 80, 16)]
    | 54 => [(.read, s.sp + 64, 16)]
    | 55 => [(.read, s.sp + 48, 16)]
    | 56 => [(.read, s.sp + 32, 16)]
    | 57 => [(.read, s.sp + 16, 16)]
    | 58 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.RecordGone.ARM64
