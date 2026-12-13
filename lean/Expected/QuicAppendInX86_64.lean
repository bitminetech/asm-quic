import Expected.QuicAppendInBaseline
import Expected.QuicTlsAppendX86_64Aligned

namespace Quic.AppendIn.X86_64

open X86 Quic.Baseline Quic.TlsAppend
open Quic.TlsAppend.X86_64 (OS)

/-- E9 encodes a signed little-endian near-jump displacement after the opcode. -/
def decode : List UInt8 → Option Instr
  | [0xe9, a, b, c, d] =>
    some ⟨.jmp (.rel ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)), 5⟩
  | _ => none

def atLeaf {os : OS} (i : Invocation os.profile) (s : TlsAppend.X86_64.State) : TlsAppend.X86_64.State :=
  {s with cpu := {s.cpu with rip := i.leaf.actualEntry}}

structure Ready (os : OS) (i : Invocation os.profile) (s : TlsAppend.X86_64.State) : Prop where
  pc : s.cpu.rip = i.wrapper.actualEntry
  bytes : snapshot s.cpu.mem.read i.wrapper.actualEntry 5 = tailBytes os.profile
  execute : ∀ j < 5, s.executable (atOffset i.wrapper.actualEntry j) ∧
    canonical (atOffset i.wrapper.actualEntry j) = true
  leaf : TlsAppend.X86_64.AlignedLoaded os i.leaf (atLeaf i s)

def fetched {os : OS} (i : Invocation os.profile)
    (s : TlsAppend.X86_64.State) (e : Access) (t : TlsAppend.X86_64.State) : Prop :=
  ∃ ins, s.cpu.rip ≠ continuation i.leaf ∧ s.cpu.ms = none ∧
    decode (snapshot s.cpu.mem.read s.cpu.rip 5) = some ins ∧
    (∀ j < ins.len, s.executable (atOffset s.cpu.rip j) ∧
      canonical (atOffset s.cpu.rip j) = true) ∧
    e = TlsAppend.X86_64.observe ins s.cpu ∧ t = {s with cpu := X86.step ins s.cpu}

def target (os : OS) : Target os.profile :=
  ⟨TlsAppend.X86_64.registered os, Ready os, fetched (os := os)⟩

def LinuxExpected : Prop := Baseline.Equal (requirements (target .linux))
def MacosExpected : Prop := Baseline.Equal (requirements (target .macos))
def WindowsExpected : Prop := Baseline.Equal (requirements (target .windows))

end Quic.AppendIn.X86_64
