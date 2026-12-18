import Expected.QuicPeerStreamLinked
import Expected.QuicHeapFreeARM64

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PeerStream.Registered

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
    | 9 => [(.read, reg s 1, 16)]
    | 11 => [(.write, s.sp + 96, 8)]
    | 18 => [(.read, s.sp + 104, 8)]
    | 23 => [(.read, reg s 19 + 16, 8)]
    | 27 => [(.read, reg s 19 + 2152, 8)]
    | 34 => [(.read, reg s 19 + 2168, 8)]
    | 37 => [(.read, reg s 19 + 2160, 8)]
    | 42 => [(.write, s.sp + 104, 16)]
    | 48 => [(.write, reg s 19 + 2160, 8)]
    | 51 => [(.read, reg s 19 + 2184, 8)]
    | 53 => [(.read, reg s 24 + 928, 8)]
    | 58 => [(.write, reg s 23, 16)]
    | 60 => [(.read, s.sp + 80, 16)]
    | 61 => [(.read, s.sp + 64, 16)]
    | 62 => [(.read, s.sp + 48, 16)]
    | 63 => [(.read, s.sp + 32, 16)]
    | 64 => [(.read, s.sp + 16, 16)]
    | 65 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.PeerStream.ARM64
