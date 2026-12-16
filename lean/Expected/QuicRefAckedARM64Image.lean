import Expected.QuicStreamDropRxARM64
import Expected.QuicRefAckedLinked
import Expected.QuicHeapFreeARM64

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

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
    | 6 => [(.read, reg s 1, 8)]
    | 8 => [(.read, reg s 20, 1)]
    | 15 => [(.read, s.sp + 64, 8)]
    | 17 => [(.read, reg s 20, 1)]
    | 20 => [(.read, reg s 20 + 8, 8)]
    | 22 => [(.read, reg s 20 + 14, 2)]
    | 23 => [(.read, reg s 20 + 1, 1)]
    | 25 => [(.write, s.sp + 72, 16)]
    | 26 => [(.write, s.sp + 88, 8)]
    | 35 => [(.read, s.sp + 48, 16)]
    | 36 => [(.read, s.sp + 32, 16)]
    | 37 => [(.read, s.sp + 16, 16)]
    | 38 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.RefAcked.ARM64
