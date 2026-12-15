import Expected.QuicStreamAdvanceX86Checked
import Expected.QuicStreamAdvanceModel

namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

structure Ready {os : OS} (l : Load os.profile) (a : Invocation os) : Prop where
  loaded : Loaded l a
  services : ∃ d, Services a d
  setup : Setup l (buffers a) a.initial.mem.read

def run {os : OS} (l : Load os.profile) (a : Invocation os) (events : List Event) (r : Cpu) : Prop :=
  FullSteps (buffers a).entry ((buffers a).rangesPC os.profile) (buffers a).heapEntry events a.initial r ∧ r.rip = continuation l

def allCalls {os : OS} (_l : Load os.profile) (a : Invocation os)
    (es : List Event) (r : Cpu) : Prop :=
  ∃ d, Services a d ∧ Checked a d es a.initial r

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

end Quic.StreamAdvance.X86_64
