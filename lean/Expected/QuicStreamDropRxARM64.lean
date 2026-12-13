import Expected.QuicStreamDropRxContract
import Expected.QuicHeapFreeARM64

namespace Quic.StreamDropRx.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamDropRx.Registered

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
    | 6 => [(.read, reg s 9 + 304, 8)]
    | 8 => [(.read, s.sp + 16, 8)]
    | 10 => [(.read, reg s 11, 8)]
    | 11 => [(.write, reg s 9 + 304, 8)]
    | 12 => [(.write, s.sp + 32, 8)]
    | 17 => [(.read, s.sp, 16)]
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

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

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

def run {os : OS} (l : Load os.profile) (a : Invocation os) (events : List Event) (r : State) : Prop :=
  Steps l.actualEntry a.callee.actualEntry events a.initial r ∧ r.pc = continuation l

def releaseCalls {os : OS} (l : Load os.profile) (a : Invocation os)
    (events : List Event) (r : State) : Prop :=
  ∀ before after s,
    events = before ++ after →
    Steps l.actualEntry a.callee.actualEntry before a.initial s →
    Steps l.actualEntry a.callee.actualEntry after s r →
    s.pc = a.callee.actualEntry →
    ∃ invocation : Quic.HeapFree.ARM64.Invocation,
      invocation.initial = s ∧ invocation.extent = a.extent ∧
      reg s 0 = (buffers a).state ∧ reg s 1 = a.initial.sp - 16 ∧
      Quic.HeapFree.ARM64.LoadedEntry a.callee invocation

noncomputable def registered (os : OS) : Model os.profile where
  Initial := Invocation os
  Final := State
  entry := Loaded
  run := run
  buffers := buffers
  before := fun a => bytes a.initial.mem
  after := fun s => bytes s.mem
  input := fun a => a.input
  status := fun s => reg s 0
  abi := fun l a r => r.pc = continuation l ∧ r.sp = a.initial.sp ∧
    r.status = .Running ∧ r.vregs = a.initial.vregs ∧
    (∀ j : BitVec 5, 18 ≤ j.toNat → r.regs.read j = a.initial.regs.read j) ∧
    ∀ v, r.mem.perm v = a.initial.mem.perm v
  callsValid := releaseCalls

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def MacosExpected : Prop := Equal (requirements (registered .macos))
def WindowsExpected : Prop := Equal (requirements (registered .windows))

end Quic.StreamDropRx.ARM64
