import Expected.QuicStreamDropX86Path
import Expected.QuicStreamDropX86Access
import Expected.QuicStreamDropModel

namespace Quic.StreamDrop.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamDrop.Registered

structure Ready {os : OS} (l : Load os.profile) (a : Invocation os) : Prop where
  loaded : Loaded l a
  access : ∃ d, Access l a d
  setup : Setup l (buffers a) a.initial.mem.read

def run {os : OS} (l : Load os.profile) (a : Invocation os) (events : List Event) (r : Cpu) : Prop :=
  FullSteps (buffers a).entry (receiveBuffers os.profile (buffers a)).entry (buffers a).heapEntry events a.initial r ∧ r.rip = continuation l

def releasePrefix {os : OS} (l : Load os.profile) (a : Invocation os)
    (events : List Event) (r : Cpu) : Prop :=
  ∀ before after s,
    events = before ++ after →
    Steps l.actualEntry a.callee.actualEntry before a.initial s →
    Steps l.actualEntry a.callee.actualEntry after s r →
    s.rip = a.callee.actualEntry →
    ∃ invocation : Quic.HeapFree.X86_64.Invocation,
      invocation.initial = s ∧ invocation.extent = a.extent ∧
      invocation.readable = a.readable ∧ invocation.writable = a.writable ∧
      invocation.executable = a.executable ∧
      s.regs.rdi = (buffers a).state ∧ s.regs.rsi = a.initial.regs.rsp - 8 ∧
      Quic.HeapFree.X86_64.LoadedEntry a.callee invocation

def straight {os : OS} (a : Invocation os) (events : List Event) (s t : Cpu) :=
  Steps (buffers a).entry (buffers a).heapEntry events s t ∧
  ∀ event ∈ events, event.pc ≠ (buffers a).heapEntry

/-- The release loop permits only checked calls to heap_free. The remainder
    consists of caller instructions and at most one fully loaded receive
    invocation with its own nested calls and exact continuation. -/
def allCalls {os : OS} (l : Load os.profile) (a : Invocation os) (es : List Event) (r : Cpu) : Prop :=
  ∃ first s, Steps (buffers a).entry (buffers a).heapEntry first a.initial s ∧
    releasePrefix l a first s ∧
    ((∃ rest, es = first ++ rest ∧ straight a rest s r) ∨
     ∃ pre inner post d, ∃ c : StreamDropRx.X86_64.Invocation os, ∃ t,
       es = first ++ pre ++ inner ++ post ∧ Access l a d ∧
       straight a pre s c.initial ∧ StreamDropRx.X86_64.buffers c = receiveBuffers os.profile (buffers a) ∧
       c.callee = d.release ∧ c.readable = a.readable ∧ c.writable = a.writable ∧ c.executable = a.executable ∧
       StreamDropRx.X86_64.Loaded d.receiver c ∧
       StreamDropRx.X86_64.run d.receiver c inner t ∧
       StreamDropRx.X86_64.releaseCalls d.receiver c inner t ∧ straight a post t r)

noncomputable def registered (os : OS) : Model os.profile where
  Initial := Invocation os
  Final := Cpu
  entry := Ready
  run := run
  buffers := buffers
  before := fun a => bytes a.initial.mem
  after := fun s => bytes s.mem
  input := fun a => a.input
  status := fun s => s.regs.rax
  abi := fun l a r => r.rip = continuation l ∧ r.regs.rsp = a.initial.regs.rsp + 8 ∧ r.ms = none ∧
    (∀ j, Quic.HeapFree.X86_64.preserved j → r.regs.get j = a.initial.regs.get j) ∧
    Quic.HeapFree.X86_64.ambient r = Quic.HeapFree.X86_64.ambient a.initial
  callsValid := allCalls

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def MacosExpected : Prop := Equal (requirements (registered .macos))
def WindowsExpected : Prop := Equal (requirements (registered .windows))

end Quic.StreamDrop.X86_64
