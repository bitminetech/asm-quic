import Expected.QuicConnTellLinked
import Expected.QuicHeapFreeARM64

namespace Quic.ConnTell.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered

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
    | 0 => [(.write, s.sp - 160, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 8 => [(.read, reg s 1, 8)]
    | 12 => [(.read, reg s 19 + 72, 8)]
    | 17 => [(.read, reg s 19 + 8, 8)]
    | 24 => [(.read, s.sp + 96, 8)]
    | 30 => [(.write, reg s 9, 16)]
    | 36 => [(.read, s.sp + 144, 8)]
    | 43 => [(.read, reg s 19 + 24, 8)]
    | 44 => [(.write, reg s 20 + 24, 8)]
    | 45 => [(.read, reg s 19 + 16, 8)]
    | 47 => [(.write, reg s 20 + 32, 8)]
    | 48 => [(.read, reg s 19 + 32, 8)]
    | 49 => [(.write, reg s 20 + 40, 8)]
    | 53 => [(.write, s.sp + 96, 8)]
    | 56 => [(.read, reg s 19 + 2384, 8)]
    | 57 => [(.write, reg s 20 + 80, 8)]
    | 60 => [(.write, s.sp + 96, 8)]
    | 63 => [(.read, reg s 19 + 72, 8)]
    | 66 => [(.write, reg s 19 + 72, 8)]
    | 67 => [(.read, reg s 19 + 72, 8)]
    | 70 => [(.read, reg s 19 + 8, 8)]
    | 73 => [(.read, reg s 19 + 2184, 8)]
    | 77 => [(.write, s.sp + 112, 8)]
    | 82 => [(.read, s.sp + 120, 8)]
    | 84 => [(.read, reg s 0 + 24, 8)]
    | 86 => [(.write, s.sp + 112, 8)]
    | 87 => [(.read, reg s 21, 8)]
    | 88 => [(.write, s.sp + 128, 8)]
    | 95 => [(.read, reg s 19 + 72, 8)]
    | 98 => [(.read, reg s 19 + 8, 8)]
    | 103 => [(.read, reg s 19 + 16, 8)]
    | 109 => [(.read, s.sp + 96, 8)]
    | 115 => [(.write, reg s 9, 16)]
    | 121 => [(.read, s.sp + 144, 8)]
    | 124 => [(.read, reg s 19 + 24, 8)]
    | 125 => [(.write, reg s 20 + 24, 8)]
    | 131 => [(.read, s.sp + 96, 8)]
    | 137 => [(.write, reg s 9, 16)]
    | 143 => [(.read, s.sp + 144, 8)]
    | 150 => [(.read, reg s 19 + 24, 8)]
    | 151 => [(.write, reg s 20 + 24, 8)]
    | 152 => [(.read, reg s 19 + 88, 8)]
    | 153 => [(.write, reg s 20 + 32, 8)]
    | 154 => [(.read, reg s 19 + 80, 8)]
    | 155 => [(.write, reg s 20 + 40, 8)]
    | 156 => [(.read, reg s 19 + 72, 8)]
    | 158 => [(.write, reg s 19 + 72, 8)]
    | 160 => [(.read, s.sp + 80, 16)]
    | 161 => [(.read, s.sp + 64, 16)]
    | 162 => [(.read, s.sp + 48, 16)]
    | 163 => [(.read, s.sp + 32, 16)]
    | 164 => [(.read, s.sp + 16, 16)]
    | 165 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.ConnTell.ARM64
