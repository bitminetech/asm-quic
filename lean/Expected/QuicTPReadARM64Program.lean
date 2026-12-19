import Expected.QuicTPReadLinked
import Expected.QuicHeapFreeARM64

namespace Quic.TPRead.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.TPRead.Registered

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
    | 0 => [(.write, s.sp - 256, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 10 => [(.write, s.sp + 160, 8)]
    | 12 => [(.write, s.sp + 168, 8)]
    | 13 => [(.write, s.sp + 176, 8)]
    | 14 => [(.write, s.sp + 184, 8)]
    | 15 => [(.write, s.sp + 192, 8)]
    | 16 => [(.write, s.sp + 200, 8)]
    | 18 => [(.write, s.sp + 208, 8)]
    | 20 => [(.write, s.sp + 216, 8)]
    | 22 => [(.write, s.sp + 224, 8)]
    | 29 => [(.write, s.sp + 128, 8)]
    | 34 => [(.write, s.sp + 104, 8)]
    | 37 => [(.read, reg s 0 + reg s 5, 1)]
    | 38 => [(.write, reg s 4 + reg s 5, 1)]
    | 47 => [(.read, s.sp + 112, 16)]
    | 48 => [(.read, s.sp + 128, 8)]
    | 58 => [(.write, s.sp + 128, 8)]
    | 63 => [(.write, s.sp + 104, 8)]
    | 66 => [(.read, reg s 0 + reg s 5, 1)]
    | 67 => [(.write, reg s 4 + reg s 5, 1)]
    | 76 => [(.read, s.sp + 112, 16)]
    | 77 => [(.read, s.sp + 128, 8)]
    | 112 => [(.write, s.sp + 128, 8)]
    | 117 => [(.write, s.sp + 104, 8)]
    | 120 => [(.read, reg s 0 + reg s 5, 1)]
    | 121 => [(.write, reg s 4 + reg s 5, 1)]
    | 130 => [(.read, s.sp + 112, 16)]
    | 131 => [(.read, s.sp + 128, 8)]
    | 140 => [(.write, s.sp + 160, 8)]
    | 146 => [(.write, s.sp + 168, 8)]
    | 150 => [(.write, s.sp + 176, 8)]
    | 154 => [(.write, s.sp + 184, 8)]
    | 158 => [(.write, s.sp + 192, 8)]
    | 165 => [(.write, s.sp + 200, 8)]
    | 177 => [(.write, s.sp + 208, 8)]
    | 185 => [(.write, s.sp + 216, 8)]
    | 191 => [(.write, s.sp + 224, 8)]
    | 193 => [(.read, reg s 19 + 16, 8)]
    | 200 => [(.read, reg s 21 + reg s 9, 1)]
    | 201 => [(.write, reg s 0 + reg s 9, 1)]
    | 206 => [(.write, s.sp + 144, 8)]
    | 212 => [(.read, reg s 19 + 16, 8)]
    | 216 => [(.read, reg s 21, 8)]
    | 217 => [(.read, reg s 21 + 8, 8)]
    | 218 => [(.write, s.sp + 232, 16)]
    | 222 => [(.read, reg s 19 + 16, 8)]
    | 230 => [(.read, reg s 21 + reg s 9, 1)]
    | 231 => [(.write, reg s 0 + reg s 9, 1)]
    | 236 => [(.write, s.sp + 144, 8)]
    | 242 => [(.read, reg s 19 + 16, 8)]
    | 244 => [(.read, reg s 19 + 72, 8)]
    | 252 => [(.read, reg s 21 + reg s 9, 1)]
    | 253 => [(.write, reg s 0 + reg s 9, 1)]
    | 258 => [(.write, s.sp + 144, 8)]
    | 263 => [(.write, s.sp + 96, 16)]
    | 264 => [(.write, s.sp + 112, 16)]
    | 265 => [(.read, s.sp + 152, 8)]
    | 270 => [(.read, reg s 19 + 16, 8)]
    | 273 => [(.read, reg s 19 + 72, 8)]
    | 278 => [(.read, s.sp + 160, 16)]
    | 279 => [(.write, reg s 11, 16)]
    | 280 => [(.read, s.sp + 176, 16)]
    | 281 => [(.write, reg s 11 + 16, 16)]
    | 282 => [(.read, s.sp + 192, 16)]
    | 283 => [(.write, reg s 11 + 32, 16)]
    | 284 => [(.read, s.sp + 208, 16)]
    | 285 => [(.write, reg s 11 + 48, 16)]
    | 286 => [(.read, s.sp + 224, 8)]
    | 287 => [(.write, reg s 19 + 2104, 8)]
    | 289 => [(.read, s.sp + 232, 16)]
    | 290 => [(.write, reg s 19 + 144, 16)]
    | 291 => [(.read, reg s 19 + 72, 8)]
    | 293 => [(.write, reg s 19 + 72, 8)]
    | 294 => [(.read, reg s 19 + 2056, 8)]
    | 295 => [(.read, reg s 19 + 2112, 8)]
    | 298 => [(.write, reg s 19 + 2112, 8)]
    | 302 => [(.read, s.sp + 80, 16)]
    | 303 => [(.read, s.sp + 64, 16)]
    | 304 => [(.read, s.sp + 48, 16)]
    | 305 => [(.read, s.sp + 32, 16)]
    | 306 => [(.read, s.sp + 16, 16)]
    | 307 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.TPRead.ARM64
