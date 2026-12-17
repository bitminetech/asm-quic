import Expected.QuicStreamFreeX86
import Expected.QuicStreamNewX86Engine
import Expected.QuicStreamNewMachine

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamNew.Registered

abbrev OS := Quic.StreamFree.X86_64.OS

structure Invocation (os : OS) where
  initial : Cpu
  caller : Load os.profile
  calls : Calls os.profile
  extent : Nat
  readable : Address → Prop
  writable : Address → Prop
  executable : Address → Prop
  input : Resources (bytes initial.mem)
    ⟨caller.actualEntry, calls.alloc.actualEntry, calls.conn.actualEntry,
      calls.index.actualEntry, initial.regs.rdi, initial.regs.rsi,
      initial.regs.rsp, initial.mem.readSize .q initial.regs.rsp, extent⟩

def buffers {os : OS} (a : Invocation os) : Buffers :=
  let s := a.initial
  ⟨a.caller.actualEntry, a.calls.alloc.actualEntry, a.calls.conn.actualEntry,
    a.calls.index.actualEntry, s.regs.rdi, s.regs.rsi,
    s.regs.rsp, s.mem.readSize .q s.regs.rsp, a.extent⟩

structure Loaded {os : OS} (load : Load os.profile) (a : Invocation os) : Prop where
  caller : a.caller = load
  pc : a.initial.rip = load.actualEntry
  live : a.initial.ms = none
  link : Resolved load a.calls
  incoming : callerBinding load (buffers a) a.initial.mem.read
    (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
  returning : (buffers a).ret = continuation load
  wrapperImage : readsImage a.initial.mem.read load.actualEntry x86Image
  calleeImage : Quic.AllocSlot.X86_64.HasImage a.calls.alloc.actualEntry a.initial.mem
  connImage : Quic.ConnIndex.X86_64.memoryImage a.calls.conn.actualEntry a.initial.mem =
    Quic.ConnIndex.Registered.image os.profile
  indexImage : Quic.StreamIndex.X86_64.memoryImage a.calls.index.actualEntry a.initial.mem =
    Quic.StreamIndex.Registered.image os.profile
  geometry : Geometry os.profile (buffers a)
  stackAligned : a.initial.regs.rsp.toNat % 16 = 8
  directionClear : a.initial.flags.df = false
  codeExecutable : ∀ r ∈ (buffers a).images os.profile, ∀ v, r.Contains v → a.executable v ∧ canonical v = true
  canonicalReturn : canonical (continuation load) = true
  readable : ∀ v, (buffers a).stateRegion.Contains v ∨ (buffers a).offsetRegion.Contains v ∨
    ((buffers a).stackRead os.profile).Contains v → a.readable v ∧ canonical v = true
  writable : ∀ v, (buffers a).stateRegion.Contains v ∨
    ((buffers a).stackWrite os.profile).Contains v → a.writable v ∧ canonical v = true

def connEntry (os : OS) (a : Invocation os) (s : Cpu) : Prop :=
  match os, a with
  | .linux, a => ∃ grant : Quic.ConnIndex.X86_64.Entry .linux a.calls.conn s,
    grant.readable = a.readable ∧ grant.writable = a.writable ∧ grant.executable = a.executable
  | .windows, a => ∃ grant : Quic.ConnIndex.X86_64.Entry .windows a.calls.conn s,
    grant.readable = a.readable ∧ grant.writable = a.writable ∧ grant.executable = a.executable
  | .macos, a => ∃ grant : Quic.ConnIndex.X86_64.Entry .macos a.calls.conn s,
    grant.readable = a.readable ∧ grant.writable = a.writable ∧ grant.executable = a.executable

def indexEntry (os : OS) (a : Invocation os) (s : Cpu) : Prop :=
  match os, a with
  | .linux, a => ∃ grant : Quic.StreamIndex.X86_64.Entry .linux a.calls.index s,
    grant.readable = a.readable ∧ grant.writable = a.writable ∧ grant.executable = a.executable
  | .windows, a => ∃ grant : Quic.StreamIndex.X86_64.Entry .windows a.calls.index s,
    grant.readable = a.readable ∧ grant.writable = a.writable ∧ grant.executable = a.executable
  | .macos, a => ∃ grant : Quic.StreamIndex.X86_64.Entry .macos a.calls.index s,
    grant.readable = a.readable ∧ grant.writable = a.writable ∧ grant.executable = a.executable

def check {os : OS} (a : Invocation os) (k : Part) (s : Cpu) : Prop :=
  match k with
  | .wrapper => True
  | .alloc => s.rip = a.calls.alloc.actualEntry → Quic.AllocSlot.X86_64.LoadedEntry a.calls.alloc s
  | .conn => s.rip = a.calls.conn.actualEntry → connEntry os a s
  | .index => s.rip = a.calls.index.actualEntry → indexEntry os a s

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) Cpu where
  cpu := engine
  initial a := a.initial
  buffers := buffers
  entry := Loaded
  check := check
  memory _ s := bytes s.mem
  input a := a.input
  status := fun s => s.regs.rax
  abi := fun l a r => r.rip = continuation l ∧ r.regs.rsp = a.initial.regs.rsp + 8 ∧ r.ms = none ∧
    (∀ j, Quic.HeapFree.X86_64.preserved j → r.regs.get j = a.initial.regs.get j) ∧
    Quic.HeapFree.X86_64.ambient r = Quic.HeapFree.X86_64.ambient a.initial

def LinuxExpected : Prop := Equal (requirements (machine .linux).model)
def MacosExpected : Prop := Equal (requirements (machine .macos).model)
def WindowsExpected : Prop := Equal (requirements (machine .windows).model)

end Quic.StreamNew.X86_64
