import Expected.QuicStreamAdvanceARM64Checked
import Expected.QuicStreamAdvanceModel

namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

structure Ready {os : OS} (l : Load os.profile) (a : Invocation os) : Prop where
  loaded : Loaded l a
  services : ∃ d, Services a d
  setup : Setup l (buffers a) a.initial.mem.read8

def run {os : OS} (l : Load os.profile) (a : Invocation os) (events : List Event) (r : State) : Prop :=
  FullSteps (buffers a).entry ((buffers a).rangesPC os.profile) (buffers a).heapEntry events a.initial r ∧ r.pc = continuation l

def allCalls {os : OS} (_l : Load os.profile) (a : Invocation os)
    (es : List Event) (r : State) : Prop :=
  ∃ d, Services a d ∧ Checked a d es a.initial r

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

end Quic.StreamAdvance.ARM64
