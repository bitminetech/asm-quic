import Expected.QuicStreamDropRxARM64
import Expected.QuicStreamAckedLinked
import Expected.QuicHeapFreeARM64

namespace Quic.StreamAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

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
    | 6 => [(.read, reg s 1, 16)]
    | 7 => [(.read, reg s 1 + 16, 16)]
    | 10 => [(.write, s.sp + 88, 8)]
    | 11 => [(.read, reg s 20 + 48, 8)]
    | 16 => [(.write, reg s 20 + 48, 8)]
    | 17 => [(.read, reg s 20 + 200, 8)]
    | 19 => [(.write, reg s 20 + 200, 8)]
    | 21 => [(.write, s.sp + 64, 16)]
    | 23 => [(.write, s.sp + 80, 8)]
    | 28 => [(.read, reg s 20 + 112, 8)]
    | 33 => [(.write, reg s 20 + 112, 8)]
    | 35 => [(.read, reg s 20 + 288, 16)]
    | 41 => [(.write, reg s 20 + 200, 1)]
    | 50 => [(.write, reg s 1, 16)]
    | 51 => [(.write, reg s 1 + 16, 8)]
    | 58 => [(.read, s.sp + 48, 16)]
    | 59 => [(.read, s.sp + 32, 16)]
    | 60 => [(.read, s.sp + 16, 16)]
    | 61 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.StreamAcked.ARM64
