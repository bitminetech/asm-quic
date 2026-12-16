import Expected.QuicRecordGoneX86
import Expected.QuicDetectLossX86Checked
import Expected.QuicDetectLossModel

namespace Quic.DetectLoss.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

def ABI {os : OS} (a : Invocation os) (s : Cpu) :=
  s.rip = (buffers a).ret ∧ s.regs.rsp = a.initial.regs.rsp + 8 ∧ s.ms = none ∧
  HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient a.initial ∧
  ∀ j, HeapFree.X86_64.preserved j → s.regs.get j = a.initial.regs.get j

noncomputable def registered (os : OS) : Model os.profile where
  Initial := Invocation os
  State := Cpu
  Log := History
  Deployment := Deployment
  buffers := buffers
  before := fun a => bytes a.initial.mem
  after := fun _ s => bytes s.mem
  input := fun a => a.input
  entry := Ready
  run := fun _ a z => rawReturn a z
  checked := fun _ a z => Checked a z
  count := count
  status := fun s => some s.regs.rax
  abi := ABI
  callees := Equal (Space.X86_64.registered (spaceOS os)).Requirements ∧
    Equal (RecordAt.X86_64.registered (recordOS os)).Requirements ∧
    Equal (RecordGone.Registered.requirements (RecordGone.X86_64.registered os)) ∧
    Equal (CCLost.X86_64.requirementsFor (ccOS os)) ∧
    Equal (PersistentCongestion.Baseline.requirements (PersistentCongestion.Baseline.x86Claims os.profile))

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.DetectLoss.Machine.X86_64
