import Expected.QuicConfirmX86Checked
import Expected.QuicConfirmModel
import Expected.QuicDiscardSpaceX86

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapFree.Registered (inside)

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
  callees := Equal (DiscardSpace.Registered.requirements (DiscardSpace.Machine.X86_64.registered os)) ∧
    Equal (HeapFree.Registered.requirements (HeapFree.X86_64.registered (freeOS os)))

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.Confirm.Machine.X86_64
