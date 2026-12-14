import Expected.QuicAppendInBaseline
import Expected.QuicTlsAppendARM64Aligned

namespace Quic.AppendIn.ARM64

open Arm64 Quic.Baseline Quic.TlsAppend
open Quic.TlsAppend.ARM64 (OS)

def tailWord : BitVec 32 := 0x17ffee88

def program (base : Address) : Program := Program.ofWords base [tailWord]

def atLeaf {os : OS} (i : Invocation os.profile) (s : TlsAppend.ARM64.State) : TlsAppend.ARM64.State :=
  {s with cpu := s.cpu.setPC i.leaf.actualEntry}

structure Ready (os : OS) (i : Invocation os.profile) (s : TlsAppend.ARM64.State) : Prop where
  pc : s.cpu.pc = i.wrapper.actualEntry
  aligned : i.wrapper.actualEntry.toNat % 4 = 0
  exec : s.cpu.mem.canExec i.wrapper.actualEntry 4 = true
  word : s.cpu.mem.read32 i.wrapper.actualEntry = tailWord
  leaf : TlsAppend.ARM64.AlignedLoaded os i.leaf (atLeaf i s)

def fetched {os : OS} (i : Invocation os.profile)
    (s : TlsAppend.ARM64.State) (e : Access) (t : TlsAppend.ARM64.State) : Prop :=
  ∃ ins, s.cpu.pc ≠ continuation i.leaf ∧ s.cpu.status = .Running ∧
    (program i.wrapper.actualEntry).fetchMem s.cpu.mem s.cpu.pc = some ins ∧
    e = TlsAppend.ARM64.observe ins s.cpu ∧
    t = {s with cpu := (program i.wrapper.actualEntry).evalInst ins s.cpu}

def target (os : OS) : Target os.profile :=
  ⟨TlsAppend.ARM64.registered os, Ready os, fetched (os := os)⟩

def LinuxExpected : Prop := Baseline.Equal (requirements (target .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (target .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (target .windows))

end Quic.AppendIn.ARM64
