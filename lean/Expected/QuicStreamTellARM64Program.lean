import Expected.QuicStreamTellLinked
import Expected.QuicHeapFreeARM64

namespace Quic.StreamTell.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered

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
    | 10 => [(.read, reg s 1, 8)]
    | 12 => [(.read, reg s 1 + 8, 8)]
    | 14 => [(.read, reg s 1 + 16, 8)]
    | 15 => [(.write, s.sp + 120, 8)]
    | 16 => [(.read, reg s 20 + 48, 8)]
    | 19 => [(.read, reg s 20 + 32, 8)]
    | 22 => [(.read, reg s 20 + 48, 8)]
    | 29 => [(.read, s.sp + 96, 8)]
    | 35 => [(.write, reg s 9, 16)]
    | 41 => [(.read, s.sp + 144, 8)]
    | 52 => [(.read, reg s 20 + 40, 8)]
    | 53 => [(.write, reg s 21 + 32, 8)]
    | 54 => [(.read, reg s 20 + 48, 8)]
    | 56 => [(.write, reg s 20 + 48, 8)]
    | 57 => [(.read, reg s 20 + 48, 8)]
    | 60 => [(.read, reg s 20 + 304, 8)]
    | 63 => [(.read, reg s 22 + 8, 8)]
    | 64 => [(.read, reg s 20 + 312, 8)]
    | 71 => [(.read, s.sp + 96, 8)]
    | 76 => [(.read, reg s 22 + 16, 8)]
    | 83 => [(.write, reg s 9, 16)]
    | 89 => [(.read, s.sp + 144, 8)]
    | 96 => [(.write, reg s 25 + 24, 8)]
    | 99 => [(.write, s.sp + 96, 8)]
    | 102 => [(.read, reg s 20 + 312, 8)]
    | 104 => [(.write, reg s 20 + 312, 8)]
    | 105 => [(.read, reg s 19 + 2144, 8)]
    | 107 => [(.write, reg s 19 + 2144, 8)]
    | 108 => [(.read, reg s 22 + 16, 8)]
    | 111 => [(.read, reg s 22, 8)]
    | 112 => [(.write, reg s 20 + 304, 8)]
    | 114 => [(.write, s.sp + 112, 8)]
    | 120 => [(.write, reg s 22 + 16, 8)]
    | 121 => [(.read, reg s 22 + 8, 8)]
    | 123 => [(.write, reg s 22 + 8, 8)]
    | 127 => [(.read, reg s 1, 1)]
    | 128 => [(.write, reg s 0, 1)]
    | 132 => [(.read, reg s 20 + 48, 8)]
    | 136 => [(.read, reg s 20 + 328, 8)]
    | 137 => [(.read, reg s 20 + 312, 8)]
    | 144 => [(.read, s.sp + 96, 8)]
    | 150 => [(.write, reg s 9, 16)]
    | 156 => [(.read, s.sp + 144, 8)]
    | 163 => [(.read, reg s 20 + 48, 8)]
    | 166 => [(.write, reg s 20 + 48, 8)]
    | 167 => [(.read, reg s 20 + 48, 8)]
    | 174 => [(.read, s.sp + 96, 8)]
    | 180 => [(.write, reg s 9, 16)]
    | 186 => [(.read, s.sp + 144, 8)]
    | 193 => [(.read, reg s 20 + 56, 8)]
    | 194 => [(.write, reg s 21 + 24, 8)]
    | 195 => [(.read, reg s 20 + 48, 8)]
    | 198 => [(.write, reg s 20 + 48, 8)]
    | 199 => [(.read, reg s 20 + 112, 8)]
    | 200 => [(.read, reg s 20 + 344, 8)]
    | 207 => [(.read, s.sp + 96, 8)]
    | 213 => [(.write, reg s 9, 16)]
    | 219 => [(.read, s.sp + 144, 8)]
    | 226 => [(.read, reg s 20 + 112, 8)]
    | 227 => [(.read, reg s 20 + 344, 8)]
    | 229 => [(.write, reg s 21 + 24, 8)]
    | 230 => [(.write, reg s 20 + 344, 8)]
    | 235 => [(.read, reg s 20 + 48, 8)]
    | 244 => [(.read, reg s 19 + 2176, 8)]
    | 246 => [(.write, reg s 19 + 2176, 8)]
    | 247 => [(.read, reg s 27 + 136, 8)]
    | 252 => [(.read, reg s 19 + 2168, 8)]
    | 255 => [(.write, reg s 19 + 2168, 8)]
    | 256 => [(.read, reg s 19 + 72, 8)]
    | 258 => [(.write, reg s 19 + 72, 8)]
    | 260 => [(.write, s.sp + 96, 8)]
    | 267 => [(.write, reg s 26, 8)]
    | 269 => [(.read, s.sp + 80, 16)]
    | 270 => [(.read, s.sp + 64, 16)]
    | 271 => [(.read, s.sp + 48, 16)]
    | 272 => [(.read, s.sp + 32, 16)]
    | 273 => [(.read, s.sp + 16, 16)]
    | 274 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.StreamTell.ARM64
