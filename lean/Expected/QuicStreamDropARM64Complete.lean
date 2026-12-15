import Expected.QuicStreamDropARM64Path
import Expected.QuicStreamDropARM64Access
import Expected.QuicStreamDropModel

namespace Quic.StreamDrop.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamDrop.Registered

structure Ready {os : OS} (l : Load os.profile) (a : Invocation os) : Prop where
  loaded : Loaded l a
  access : ∃ d, Access l a d
  setup : Setup l (buffers a) a.initial.mem.read8

def run {os : OS} (l : Load os.profile) (a : Invocation os) (events : List Event) (r : State) : Prop :=
  FullSteps (buffers a).entry (receiveBuffers os.profile (buffers a)).entry (buffers a).heapEntry events a.initial r ∧ r.pc = continuation l

def releasePrefix {os : OS} (l : Load os.profile) (a : Invocation os)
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

def straight {os : OS} (a : Invocation os) (events : List Event) (s t : State) :=
  Steps (buffers a).entry (buffers a).heapEntry events s t ∧
  ∀ event ∈ events, event.pc ≠ (buffers a).heapEntry

/-- The release loop permits only checked calls to heap_free. The remainder
    consists of caller instructions and at most one fully loaded receive
    invocation with its own nested calls and exact continuation. -/
def allCalls {os : OS} (l : Load os.profile) (a : Invocation os) (es : List Event) (r : State) : Prop :=
  ∃ first s, Steps (buffers a).entry (buffers a).heapEntry first a.initial s ∧
    releasePrefix l a first s ∧
    ((∃ rest, es = first ++ rest ∧ straight a rest s r) ∨
     ∃ pre inner post d, ∃ c : StreamDropRx.ARM64.Invocation os, ∃ t,
       es = first ++ pre ++ inner ++ post ∧ Access l a d ∧
       straight a pre s c.initial ∧ StreamDropRx.ARM64.buffers c = receiveBuffers os.profile (buffers a) ∧
       c.callee = d.release ∧
       StreamDropRx.ARM64.Loaded d.receiver c ∧
       StreamDropRx.ARM64.run d.receiver c inner t ∧
       StreamDropRx.ARM64.releaseCalls d.receiver c inner t ∧ straight a post t r)

noncomputable def registered (os : OS) : Model os.profile where
  Initial := Invocation os
  Final := State
  entry := Ready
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
  callsValid := allCalls

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def MacosExpected : Prop := Equal (requirements (registered .macos))
def WindowsExpected : Prop := Equal (requirements (registered .windows))

end Quic.StreamDrop.ARM64
