import Expected.QuicStreamResetLocalX86Access
import Expected.QuicStreamResetLocalModel

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

inductive FullSteps (wrapper drop receiver callee : Address) : List Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : FullSteps wrapper drop receiver callee [] s s
  | drop {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ StreamDrop.Registered.x86Sites) (pc : s.rip = addr drop off)
      (live : s.ms = none) (loaded : StreamDrop.X86_64.fetch drop off s = some i)
      (tail : FullSteps wrapper drop receiver callee events (step i s) t) :
      FullSteps wrapper drop receiver callee (StreamDrop.X86_64.observe drop off s :: events) s t
  | callee {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ Quic.HeapFree.X86_64.sites) (pc : s.rip = addr callee off)
      (live : s.ms = none) (loaded : Quic.HeapFree.X86_64.fetch callee s = some i)
      (tail : FullSteps wrapper drop receiver callee events (step i s) t) :
      FullSteps wrapper drop receiver callee (Quic.HeapFree.X86_64.observe callee off s :: events) s t
  | receiver {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ StreamDropRx.Registered.x86Sites) (pc : s.rip = addr receiver off)
      (live : s.ms = none) (loaded : StreamDropRx.X86_64.fetch receiver off s = some i)
      (tail : FullSteps wrapper drop receiver callee events (step i s) t) :
      FullSteps wrapper drop receiver callee (StreamDropRx.X86_64.observe receiver off s :: events) s t
  | wrapper {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = addr wrapper off)
      (live : s.ms = none) (loaded : fetch wrapper off s = some i)
      (tail : FullSteps wrapper drop receiver callee events (step i s) t) :
      FullSteps wrapper drop receiver callee (observe wrapper off s :: events) s t

def run {os : OS} (l : Load os.profile) (a : Invocation os) (events : List Event) (r : Cpu) : Prop :=
  FullSteps (buffers a).entry (buffers a).dropEntry ((buffers a).receiver os.profile).entry (buffers a).heapEntry events a.initial r ∧ r.rip = continuation l

/-- Each wrapper-only segment consists of retired reset instructions.
    A cleanup segment starts at the actual call destination and includes
    the callee's checked receiver and allocator calls. -/
def allCalls {os : OS} (l : Load os.profile) (a : Invocation os) (es : List Event) (r : Cpu) : Prop :=
  a.caller = l ∧
  (Steps (buffers a).entry es a.initial r ∨
   ∃ pre inner post, ∃ c : StreamDrop.X86_64.Invocation os, ∃ t,
    es = pre ++ inner ++ post ∧
    Steps (buffers a).entry pre a.initial c.initial ∧
    StreamDrop.X86_64.buffers c = (buffers a).drop os.profile ∧ c.callee = a.heapLoad ∧
    c.readable = a.readable ∧ c.writable = a.writable ∧ c.executable = a.executable ∧
    StreamDrop.X86_64.Ready a.callee c ∧
    StreamDrop.X86_64.run a.callee c inner t ∧ StreamDrop.X86_64.allCalls a.callee c inner t ∧
    Steps (buffers a).entry post t r)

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

end Quic.StreamResetLocal.X86_64
