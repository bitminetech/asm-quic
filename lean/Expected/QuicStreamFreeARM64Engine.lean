import Expected.QuicStreamFreeExecution
import Expected.QuicConnAtARM64
import Expected.QuicStreamAtARM64
import Expected.QuicStreamIndexARM64
import Expected.QuicHeapFreeARM64

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered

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
    | 0 => [(.write, s.sp - 128, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 8 => [(.read, reg s 1, 8)]
    | 14 => [(.read, s.sp + 104, 8)]
    | 17 => [(.read, reg s 20 + 72, 8)]
    | 20 => [(.read, reg s 9, 8)]
    | 21 => [(.write, reg s 20 + 72, 8)]
    | 22 => [(.write, s.sp + 112, 8)]
    | 27 => [(.read, reg s 20 + 304, 8)]
    | 30 => [(.read, reg s 9, 8)]
    | 31 => [(.write, reg s 20 + 304, 8)]
    | 32 => [(.write, s.sp + 112, 8)]
    | 38 => [(.write, s.sp + 96, 8)]
    | 43 => [(.read, s.sp + 104, 8)]
    | 44 => [(.read, reg s 21 + 2184, 8)]
    | 47 => [(.read, reg s 20 + 24, 8)]
    | 48 => [(.write, reg s 21 + 2184, 8)]
    | 53 => [(.write, s.sp + 96, 8)]
    | 58 => [(.read, s.sp + 104, 8)]
    | 60 => [(.read, reg s 0 + 24, 8)]
    | 63 => [(.read, reg s 20 + 24, 8)]
    | 64 => [(.write, reg s 0 + 24, 8)]
    | 65 => [(.write, reg s 20 + 4, 4)]
    | 67 => [(.read, s.sp + 80, 16)]
    | 68 => [(.read, s.sp + 64, 16)]
    | 69 => [(.read, s.sp + 48, 16)]
    | 70 => [(.read, s.sp + 32, 16)]
    | 71 => [(.read, s.sp + 16, 16)]
    | 72 => [(.read, s.sp, 16)]
    | _ => []⟩

def code : Part → Address → Program
  | .wrapper => program
  | .heap => Quic.HeapFree.ARM64.program
  | .conn => Quic.ConnAt.ARM64.program
  | .index => Quic.StreamIndex.ARM64.program
  | .slot => Quic.StreamAt.ARM64.program

def lookupEvent (store : Nat) (s : State) (site : Nat) : Event :=
  ⟨s.pc, 4, if site = 0 then [(.read, reg s 1, 8)]
    else if site = 1 then [(.read, reg s 0, 8)]
    else if site = store then [(.write, reg s 2, 8)] else []⟩

def observation (k : Part) (base : Address) (s : State) : Event :=
  let site := (s.pc - base).toNat / 4
  match k with
  | .wrapper => observe base site s
  | .heap => Quic.HeapFree.ARM64.observe base site s
  | .index => lookupEvent 7 s site
  | .conn | .slot => lookupEvent 5 s site

def engine : Engine State where
  pc s := some s.pc
  instruction k base s e u :=
    Step (code k base) s u ∧ e = observation k base s

end Quic.StreamFree.ARM64
