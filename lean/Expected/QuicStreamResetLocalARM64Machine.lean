import Expected.QuicStreamResetLocalLinked
import Expected.QuicStreamDropARM64Complete

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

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
    | 0 => [(.write, s.sp - 16, 16)]
    | 2 => [(.read, reg s 1, 8)]
    | 4 => [(.read, reg s 2, 8)]
    | 5 => [(.write, reg s 3 + 64, 8)]
    | 6 => [(.read, reg s 3 + 48, 8)]
    | 16 => [(.write, reg s 3 + 48, 8)]
    | 19 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Steps (wrapper : Address) : List Event → State → State → Prop where
  | stop (s : State) : Steps wrapper [] s s
  | wrapper {s u t : State} {i : Fin words.length} {events : List Event}
      (pc : s.pc = wrapper + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program wrapper) s u)
      (tail : Steps wrapper events u t) :
      Steps wrapper (observe wrapper i.val s :: events) s t

end Quic.StreamResetLocal.ARM64
