import Expected.QuicFinishedMacLinked
import Expected.QuicHeapFreeARM64

namespace Quic.FinishedMac.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FinishedMac.Registered

abbrev reg := Quic.HeapFree.ARM64.reg
abbrev bytes := Quic.HeapFree.ARM64.bytes

def words (win : Bool) : List (BitVec 32) :=
  armSites.map fun i =>
    (armImage win)[i + 3]!.toBitVec ++ (armImage win)[i + 2]!.toBitVec ++
      (armImage win)[i + 1]!.toBitVec ++ (armImage win)[i]!.toBitVec

def program (win : Bool) (base : Address) : Program := Program.ofWords base (words win) [] noSyscalls

def HasImage (win : Bool) (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin (words win).length,
    let pc := base + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (words win)[i.val]

def observe (base : Address) (site : Nat) (s : State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => [(.write, s.sp - 112, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 11 => [(.write, s.sp + 16, 8)]
    | 16 => [(.write, s.sp, 8)]
    | 18 => [(.write, s.sp + 8, 8)]
    | 19 => [(.write, s.sp + 72, 8)]
    | 24 => [(.write, s.sp + 56, 8)]
    | 26 => [(.write, s.sp + 64, 8)]
    | 40 => [(.write, s.sp + 368, 8)]
    | 42 => [(.write, s.sp + 376, 8)]
    | 48 => [(.read, s.sp + 376, 8)]
    | 50 => [(.read, s.sp + 368, 8)]
    | 53 => [(.read, reg s 1, 8)]
    | 54 => [(.write, reg s 0, 8)]
    | 58 => [(.read, reg s 1, 1)]
    | 59 => [(.write, reg s 0, 1)]
    | 63 => [(.write, s.sp + 112, 8)]
    | 70 => [(.read, s.sp + 80, 16)]
    | 71 => [(.read, s.sp + 64, 16)]
    | 72 => [(.read, s.sp + 48, 16)]
    | 73 => [(.read, s.sp + 32, 16)]
    | 74 => [(.read, s.sp + 16, 16)]
    | 75 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.FinishedMac.ARM64
