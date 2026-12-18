import Expected.QuicOnStopSendingLinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStopSending.Registered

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
    | 7 => [(.read, reg s 1 + 16, 8)]
    | 9 => [(.read, reg s 20 + 8, 8)]
    | 12 => [(.read, reg s 10 + 48, 8)]
    | 15 => [(.write, reg s 10 + 56, 8)]
    | 16 => [(.write, reg s 10 + 64, 8)]
    | 22 => [(.write, reg s 10 + 48, 8)]
    | 26 => [(.read, s.sp + 48, 16)]
    | 27 => [(.read, s.sp + 32, 16)]
    | 28 => [(.read, s.sp + 16, 16)]
    | 29 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.OnStopSending.ARM64
