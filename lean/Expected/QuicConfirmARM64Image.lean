import Expected.QuicStreamDropRxARM64
import Expected.QuicConfirmImages
import Expected.QuicHeapFreeARM64

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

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
    | 8 => [(.read, reg s 1, 8)]
    | 10 => [(.read, reg s 19 + 72, 8)]
    | 12 => [(.write, reg s 19 + 72, 8)]
    | 15 => [(.write, s.sp + 96, 16)]
    | 18 => [(.read, reg s 19 + 2032, 8)]
    | 19 => [(.write, s.sp + 96, 8)]
    | 23 => [(.write, reg s 19 + 2032, 8)]
    | 25 => [(.read, s.sp + 80, 16)]
    | 26 => [(.read, s.sp + 64, 16)]
    | 27 => [(.read, s.sp + 48, 16)]
    | 28 => [(.read, s.sp + 32, 16)]
    | 29 => [(.read, s.sp + 16, 16)]
    | 30 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.Confirm.Machine.ARM64
