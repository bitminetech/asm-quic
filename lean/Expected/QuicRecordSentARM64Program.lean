import Expected.QuicRecordSentLinked
import Expected.QuicHeapFreeARM64

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordSent.Registered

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
    | 7 => [(.read, reg s 20, 8)]
    | 13 => [(.read, s.sp + 64, 8)]
    | 15 => [(.read, reg s 21 + 2216, 8)]
    | 17 => [(.write, reg s 21 + 2216, 8)]
    | 18 => [(.read, reg s 20 + 8, 8)]
    | 19 => [(.write, reg s 10, 8)]
    | 20 => [(.read, reg s 19 + 208, 8)]
    | 21 => [(.write, reg s 10 + 8, 8)]
    | 22 => [(.read, reg s 20 + 24, 8)]
    | 23 => [(.read, reg s 20 + 32, 8)]
    | 24 => [(.read, reg s 20 + 16, 8)]
    | 25 => [(.read, reg s 20 + 40, 8)]
    | 30 => [(.write, reg s 10 + 16, 8)]
    | 34 => [(.write, s.sp + 72, 8)]
    | 39 => [(.read, reg s 21 + 2224, 8)]
    | 40 => [(.read, reg s 20 + 40, 8)]
    | 42 => [(.write, reg s 21 + 2224, 8)]
    | 48 => [(.read, s.sp + 64, 8)]
    | 50 => [(.read, reg s 10 + 488, 8)]
    | 52 => [(.write, reg s 10 + 488, 8)]
    | 53 => [(.read, reg s 19 + 208, 8)]
    | 54 => [(.write, reg s 10 + 64, 8)]
    | 59 => [(.read, s.sp + 48, 16)]
    | 60 => [(.read, s.sp + 32, 16)]
    | 61 => [(.read, s.sp + 16, 16)]
    | 62 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.RecordSent.ARM64
