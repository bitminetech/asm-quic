import Expected.QuicOnFinLinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnFin.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnFin.Registered

abbrev reg := Quic.HeapFree.ARM64.reg
abbrev bytes := Quic.HeapFree.ARM64.bytes

def words : List (BitVec 32) :=
  armSites.map fun i =>
    armImage[i + 3]!.toBitVec ++ armImage[i + 2]!.toBitVec ++
      armImage[i + 1]!.toBitVec ++ armImage[i]!.toBitVec

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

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
    | 13 => [(.read, reg s 22, 16)]
    | 14 => [(.read, reg s 22 + 16, 16)]
    | 18 => [(.write, reg s 22, 16)]
    | 19 => [(.write, reg s 22 + 16, 16)]
    | 24 => [(.read, reg s 0, 1)]
    | 25 => [(.write, reg s 9, 1)]
    | 31 => [(.write, s.sp + 64, 8)]
    | 35 => [(.read, s.sp + 72, 8)]
    | 37 => [(.write, s.sp, 16)]
    | 38 => [(.write, s.sp + 16, 16)]
    | 39 => [(.write, s.sp + 32, 16)]
    | 40 => [(.write, s.sp + 48, 16)]
    | 46 => [(.read, s.sp + 80, 16)]
    | 47 => [(.read, s.sp + 64, 16)]
    | 48 => [(.read, s.sp + 48, 16)]
    | 49 => [(.read, s.sp + 32, 16)]
    | 50 => [(.read, s.sp + 16, 16)]
    | 51 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.OnFin.ARM64
