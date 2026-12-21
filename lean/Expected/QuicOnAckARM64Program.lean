import Expected.QuicOnAckLinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered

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

def observe (base : Address) (site : Nat) (s : Arm64.State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => [(.write, s.sp - 128, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 9 => [(.read, reg s 1, 16)]
    | 12 => [(.read, reg s 1 + 16, 16)]
    | 15 => [(.read, reg s 19 + 72, 8)]
    | 17 => [(.write, s.sp + 32, 8)]
    | 19 => [(.write, s.sp + 160, 8)]
    | 23 => [(.read, s.sp + 168, 8)]
    | 26 => [(.read, reg s 21 + 8, 8)]
    | 27 => [(.read, reg s 26 + 16, 8)]
    | 32 => [(.read, reg s 19 + 16, 8)]
    | 34 => [(.read, reg s 19 + 72, 8)]
    | 40 => [(.write, reg s 26 + 16, 8)]
    | 41 => [(.read, reg s 19 + 2192, 8)]
    | 43 => [(.read, reg s 19 + 2200, 8)]
    | 46 => [(.read, reg s 9 + 16, 8)]
    | 47 => [(.read, reg s 9, 8)]
    | 50 => [(.read, reg s 9 + 16, 8)]
    | 54 => [(.read, reg s 9, 8)]
    | 59 => [(.read, reg s 14, 16)]
    | 69 => [(.read, reg s 21 + 8, 8)]
    | 73 => [(.read, reg s 9 + 8, 8)]
    | 74 => [(.write, s.sp, 8)]
    | 76 => [(.write, reg s 9 + 16, 8)]
    | 81 => [(.read, reg s 19 + 2216, 8)]
    | 85 => [(.write, s.sp + 144, 8)]
    | 90 => [(.read, s.sp + 152, 8)]
    | 93 => [(.read, reg s 0 + 16, 8)]
    | 99 => [(.read, reg s 0, 8)]
    | 104 => [(.read, reg s 12, 16)]
    | 115 => [(.read, reg s 21 + 8, 8)]
    | 119 => [(.read, reg s 0 + 8, 8)]
    | 120 => [(.write, s.sp, 8)]
    | 124 => [(.write, reg s 0 + 16, 8)]
    | 127 => [(.write, s.sp + 144, 16)]
    | 129 => [(.write, s.sp + 160, 8)]
    | 138 => [(.read, reg s 27 + 208, 8)]
    | 139 => [(.read, s.sp, 8)]
    | 147 => [(.write, s.sp + 16, 8)]
    | 148 => [(.write, s.sp + 24, 8)]
    | 156 => [(.write, s.sp + 8, 16)]
    | 161 => [(.read, reg s 19 + 2216, 8)]
    | 165 => [(.write, s.sp + 144, 8)]
    | 170 => [(.read, s.sp + 152, 8)]
    | 173 => [(.read, reg s 0 + 16, 8)]
    | 177 => [(.write, reg s 0 + 16, 8)]
    | 178 => [(.read, reg s 0 + 8, 8)]
    | 180 => [(.write, s.sp + 8, 16)]
    | 188 => [(.read, reg s 19 + 2192, 8)]
    | 191 => [(.read, reg s 19 + 16, 8)]
    | 193 => [(.read, reg s 19 + 72, 8)]
    | 196 => [(.write, s.sp + 160, 8)]
    | 200 => [(.read, s.sp + 168, 8)]
    | 202 => [(.read, reg s 0 + 16, 8)]
    | 205 => [(.write, reg s 19 + 2296, 8)]
    | 211 => [(.read, s.sp + 80, 16)]
    | 212 => [(.read, s.sp + 64, 16)]
    | 213 => [(.read, s.sp + 48, 16)]
    | 214 => [(.read, s.sp + 32, 16)]
    | 215 => [(.read, s.sp + 16, 16)]
    | 216 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.OnAck.ARM64
