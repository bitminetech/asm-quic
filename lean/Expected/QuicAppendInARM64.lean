import Expected.QuicAppendInBaseline
import Expected.QuicAppendInLeafARM64

namespace Quic.AppendIn.ARM64

open Arm64 Quic.Baseline Quic.AppendIn.Leaf
open Quic.AppendIn.Leaf.ARM64 (OS)

def tailWord : BitVec 32 := 0x17ffeec8

def program (base : Address) : Program := Program.ofWords base [tailWord]

def atLeaf {os : OS} (i : Invocation os.profile) (s : Leaf.ARM64.State) : Leaf.ARM64.State :=
  {s with cpu := s.cpu.setPC i.leaf.actualEntry}

structure Ready (os : OS) (i : Invocation os.profile) (s : Leaf.ARM64.State) : Prop where
  pc : s.cpu.pc = i.wrapper.actualEntry
  aligned : i.wrapper.actualEntry.toNat % 4 = 0
  exec : s.cpu.mem.canExec i.wrapper.actualEntry 4 = true
  word : s.cpu.mem.read32 i.wrapper.actualEntry = tailWord
  leaf : Leaf.ARM64.Loaded os i.leaf (atLeaf i s)

def fetched {os : OS} (i : Invocation os.profile)
    (s : Leaf.ARM64.State) (e : Access) (t : Leaf.ARM64.State) : Prop :=
  ∃ ins, s.cpu.pc ≠ continuation i.leaf ∧ s.cpu.status = .Running ∧
    (program i.wrapper.actualEntry).fetchMem s.cpu.mem s.cpu.pc = some ins ∧
    e = Leaf.ARM64.observe ins s.cpu ∧
    t = {s with cpu := (program i.wrapper.actualEntry).evalInst ins s.cpu}

def target (os : OS) : Target os.profile :=
  ⟨Leaf.ARM64.machine os, Ready os, fetched (os := os)⟩

def LinuxExpected : Prop := Baseline.Equal (requirements (target .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (target .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (target .windows))

end Quic.AppendIn.ARM64
