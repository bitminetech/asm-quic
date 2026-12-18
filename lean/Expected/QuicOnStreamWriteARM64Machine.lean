import Expected.QuicOnStreamWriteARM64Platform
import Expected.QuicOnStreamWriteMachine

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

noncomputable def machine (os : OS) : Machine os.profile (Invocation os) State where
  cpu := engine
  initial := Invocation.initial
  buffers := Invocation.b
  input := Invocation.x
  children := children
  loaded := Loaded
  memory _ s := bytes s.mem
  status := fun s => reg s 0
  abi := fun a r => r.pc = a.b.ret ∧ r.sp = a.initial.sp ∧
    r.status = .Running ∧ r.vregs = a.initial.vregs ∧ r.tpidrEl0 = a.initial.tpidrEl0 ∧
    r.fpsr = a.initial.fpsr ∧
    (∀ j : BitVec 5, 18 ≤ j.toNat → r.regs.read j = a.initial.regs.read j) ∧
    ∀ v, r.mem.perm v = a.initial.mem.perm v

def LinuxExpected : Prop := Equal (requirements (machine .linux))
def MacosExpected : Prop := Equal (requirements (machine .macos))
def WindowsExpected : Prop := Equal (requirements (machine .windows))

end Quic.OnStreamWrite.ARM64
