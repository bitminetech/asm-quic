import Expected.QuicStreamFreeARM64
import Expected.QuicConnFreeARM64Engine
import Expected.QuicConnFreeMachine

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnFree.Registered

abbrev OS := Quic.StreamFree.ARM64.OS

structure Invocation (os : OS) where
  initial : State
  caller : Load os.profile
  calls : Calls os.profile
  extent : Nat
  input : Resources (bytes initial.mem)
    ⟨caller.actualEntry, calls.stream.actualEntry, calls.nested.send.actualEntry, calls.nested.conn.actualEntry,
      calls.nested.index.actualEntry, calls.slot.actualEntry, reg initial 0, reg initial 1,
      initial.sp, reg initial 30, extent⟩

def buffers {os : OS} (a : Invocation os) : Buffers :=
  ⟨a.caller.actualEntry, a.calls.stream.actualEntry, a.calls.nested.send.actualEntry, a.calls.nested.conn.actualEntry,
    a.calls.nested.index.actualEntry, a.calls.slot.actualEntry, reg a.initial 0, reg a.initial 1,
    a.initial.sp, reg a.initial 30, a.extent⟩

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  pc : a.initial.pc = load.actualEntry
  live : a.initial.status = .Running
  link : Resolved load a.calls
  incoming : callerBinding load (buffers a) a.initial.mem.read8
    (fun v n => a.initial.mem.canExec v n = true)
  returning : reg a.initial 30 = continuation load
  wrapperImage : HasImage load.actualEntry a.initial.mem
  streamImage : Quic.StreamFree.ARM64.HasImage a.calls.stream.actualEntry a.initial.mem
  streamExecutable : ∀ v n, inside ((buffers a).stream os.profile) v n →
    a.initial.mem.canExec v n = true
  calleeImage : Quic.HeapFree.ARM64.HasImage a.calls.nested.send.actualEntry a.initial.mem
  connImage : Quic.ConnAt.ARM64.HasImage a.calls.nested.conn.actualEntry a.initial.mem
  indexImage : Quic.StreamIndex.ARM64.HasImage a.calls.nested.index.actualEntry a.initial.mem
  slotImage : Quic.StreamAt.ARM64.HasImage a.calls.slot.actualEntry a.initial.mem
  executable : ∀ v n, inside ((buffers a).code os.profile) v n →
    a.initial.mem.canExec v n = true
  geometry : Geometry os.profile (buffers a)
  stackAligned : a.initial.sp.toNat % 16 = 0
  readable : ∀ v n, inside (buffers a).stateRegion v n ∨ inside (buffers a).offsetRegion v n ∨
    inside ((buffers a).stackRead os.profile) v n → a.initial.mem.canRead v n = true
  writable : ∀ v n, inside (buffers a).stateRegion v n ∨
    inside ((buffers a).stackWrite os.profile) v n → a.initial.mem.canWrite v n = true

def connEntry (os : OS) (a : Invocation os) (s : State) : Prop :=
  match os, a with
  | .linux, a => Quic.ConnAt.ARM64.Entry .linux a.calls.nested.conn s
  | .windows, a => Quic.ConnAt.ARM64.Entry .windows a.calls.nested.conn s
  | .macos, a => Quic.ConnAt.ARM64.Entry .macos a.calls.nested.conn s

def indexEntry (os : OS) (a : Invocation os) (s : State) : Prop :=
  match os, a with
  | .linux, a => Quic.StreamIndex.ARM64.Entry .linux a.calls.nested.index s
  | .windows, a => Quic.StreamIndex.ARM64.Entry .windows a.calls.nested.index s
  | .macos, a => Quic.StreamIndex.ARM64.Entry .macos a.calls.nested.index s

def slotEntry (os : OS) (a : Invocation os) (s : State) : Prop :=
  match os, a with
  | .linux, a => Quic.StreamAt.ARM64.Entry .linux a.calls.slot s
  | .windows, a => Quic.StreamAt.ARM64.Entry .windows a.calls.slot s
  | .macos, a => Quic.StreamAt.ARM64.Entry .macos a.calls.slot s

def innerSlotEntry (os : OS) (a : Invocation os) (s : State) : Prop :=
  match os, a with
  | .linux, a => Quic.StreamAt.ARM64.Entry .linux a.calls.nested.slot s
  | .windows, a => Quic.StreamAt.ARM64.Entry .windows a.calls.nested.slot s
  | .macos, a => Quic.StreamAt.ARM64.Entry .macos a.calls.nested.slot s

def check {os : OS} (a : Invocation os) (k : Part) (s : State) : Prop :=
  match k with
  | .wrapper => True
  | .stream => s.pc = a.calls.stream.actualEntry →
    ∃ child : Quic.StreamFree.ARM64.Invocation os,
    child.initial = s ∧ child.extent = a.extent ∧ child.calls = a.calls.nested ∧
    Quic.StreamFree.ARM64.Loaded a.calls.stream child
  | .heap => s.pc = a.calls.nested.send.actualEntry →
    ∃ child : Quic.HeapFree.ARM64.Invocation,
    child.initial = s ∧ child.extent = a.extent ∧
    ((∃ site, Quic.HeapFree.ARM64.LoadedEntry (a.calls.heap site) child) ∨
      Quic.HeapFree.ARM64.LoadedEntry a.calls.nested.send child ∨
      Quic.HeapFree.ARM64.LoadedEntry a.calls.nested.receive child)
  | .conn => s.pc = a.calls.nested.conn.actualEntry → connEntry os a s
  | .index => s.pc = a.calls.nested.index.actualEntry → indexEntry os a s
  | .slot => s.pc = a.calls.slot.actualEntry → slotEntry os a s ∨ innerSlotEntry os a s

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) State where
  cpu := engine
  initial a := a.initial
  buffers := buffers
  entry := Loaded
  check := check
  memory _ s := bytes s.mem
  input a := a.input
  status := fun s => reg s 0
  abi := fun l a r => r.pc = continuation l ∧ r.sp = a.initial.sp ∧
    r.status = .Running ∧ r.vregs = a.initial.vregs ∧ r.tpidrEl0 = a.initial.tpidrEl0 ∧
    r.fpsr = a.initial.fpsr ∧
    (∀ j : BitVec 5, 18 ≤ j.toNat → r.regs.read j = a.initial.regs.read j) ∧
    ∀ v, r.mem.perm v = a.initial.mem.perm v

def LinuxExpected : Prop := Equal (requirements (machine .linux).model)
def MacosExpected : Prop := Equal (requirements (machine .macos).model)
def WindowsExpected : Prop := Equal (requirements (machine .windows).model)

end Quic.ConnFree.ARM64
