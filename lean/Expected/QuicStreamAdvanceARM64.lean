import Expected.QuicStreamDropRxARM64
import Expected.QuicStreamAdvanceContract
import Expected.QuicHeapFreeARM64

namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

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
    | 0 => [(.write, s.sp - 48, 16)]
    | 2 => [(.read, reg s 1, 8)]
    | 4 => [(.write, s.sp + 16, 16)]
    | 5 => [(.read, s.sp + 24, 8)]
    | 6 => [(.read, reg s 9 + 200, 1)]
    | 8 => [(.read, reg s 9 + 208, 16)]
    | 9 => [(.read, reg s 9 + 112, 8)]
    | 14 => [(.write, reg s 9 + 112, 8)]
    | 17 => [(.write, s.sp + 32, 16)]
    | 21 => [(.read, s.sp + 24, 8)]
    | 22 => [(.read, reg s 9 + 72, 8)]
    | 24 => [(.read, s.sp + 16, 8)]
    | 26 => [(.read, reg s 11 + 8, 8)]
    | 27 => [(.read, reg s 9 + 88, 8)]
    | 29 => [(.read, reg s 9 + 112, 8)]
    | 32 => [(.write, reg s 9 + 88, 8)]
    | 33 => [(.read, reg s 11, 8)]
    | 34 => [(.write, reg s 9 + 72, 8)]
    | 36 => [(.write, reg s 9 + 80, 8)]
    | 37 => [(.write, s.sp + 32, 8)]
    | 41 => [(.read, reg s 9 + 200, 8)]
    | 43 => [(.read, reg s 9 + 112, 8)]
    | 44 => [(.read, reg s 9 + 96, 8)]
    | 47 => [(.read, reg s 9 + 48, 8)]
    | 49 => [(.write, reg s 9 + 48, 8)]
    | 51 => [(.read, s.sp, 16)]
    | _ => []⟩

inductive Steps (wrapper callee : Address) : List Event → State → State → Prop where
  | stop (s : State) : Steps wrapper callee [] s s
  | wrapper {s u t : State} {i : Fin words.length} {events : List Event}
      (pc : s.pc = wrapper + BitVec.ofNat 64 (4 * i.val))
      (step : Step (program wrapper) s u)
      (tail : Steps wrapper callee events u t) :
      Steps wrapper callee (observe wrapper i.val s :: events) s t
  | callee {s u t : State} {i : Fin Quic.HeapFree.ARM64.words.length} {events : List Event}
      (pc : s.pc = callee + BitVec.ofNat 64 (4 * i.val))
      (step : Step (Quic.HeapFree.ARM64.program callee) s u)
      (tail : Steps wrapper callee events u t) :
      Steps wrapper callee (Quic.HeapFree.ARM64.observe callee i.val s :: events) s t

abbrev OS := Quic.StreamDropRx.ARM64.OS
abbrev OS.profile : OS → Profile := Quic.StreamDropRx.ARM64.OS.profile

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  callee : Load os.profile
  extent : Nat
  input : Input (bytes initial.mem)
    ⟨caller.actualEntry, callee.actualEntry, reg initial 0, reg initial 1,
      initial.sp, reg initial 30, extent⟩

def buffers {os : OS} (a : Invocation os) : Buffers :=
  ⟨a.caller.actualEntry, a.callee.actualEntry, reg a.initial 0, reg a.initial 1,
    a.initial.sp, reg a.initial 30, a.extent⟩

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  pc : a.initial.pc = load.actualEntry
  live : a.initial.status = .Running
  link : releaseLoad load a.callee
  incoming : callerBinding load (buffers a) a.initial.mem.read8
  returning : reg a.initial 30 = continuation load
  wrapperImage : HasImage load.actualEntry a.initial.mem
  calleeImage : Quic.HeapFree.ARM64.HasImage a.callee.actualEntry a.initial.mem
  geometry : Geometry os.profile (buffers a)
  stackAligned : a.initial.sp.toNat % 16 = 0
  readable : ∀ v n, inside (buffers a).stateRegion v n ∨ inside (buffers a).offsetRegion v n ∨
    inside ((buffers a).stackRead os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside (buffers a).stateRegion v n ∨
    inside ((buffers a).stackWrite os.profile) v n → a.initial.mem.canWrite v n = true

end Quic.StreamAdvance.ARM64
