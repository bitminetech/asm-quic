import Expected.QuicRefAckedARM64Checked
import Expected.QuicRefAckedModel
import Expected.QuicStreamAckedARM64

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

def ABI {os : OS} (a : Invocation os) (s : State) :=
  s.pc = (buffers a).ret ∧ s.sp = a.initial.sp ∧ s.status = .Running ∧
  s.vregs = a.initial.vregs ∧ (∀ j : BitVec 5, 18 ≤ j.toNat → s.regs.read j = a.initial.regs.read j) ∧
  ∀ v, s.mem.perm v = a.initial.mem.perm v

noncomputable def registered (os : OS) : Model os.profile where
  Initial := Invocation os
  State := State
  Log := History
  Deployment := Deployment
  buffers := buffers
  before := fun a => bytes a.initial.mem
  after := fun _ s => bytes s.mem
  input := fun a => a.input
  entry := Ready
  run := fun _ a z => rawReturn a z
  checked := fun _ a z => Checked a z
  count := History.count
  status := fun s => some (reg s 0)
  abi := ABI
  callees := Equal (RefStream.ARM64.registered (findOS os)).Requirements ∧
    Equal (StreamResetAcked.ARM64.registered (markOS os)).Requirements ∧
    Equal (StreamAcked.Registered.requirements (StreamAcked.ARM64.registered os))

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.RefAcked.ARM64
