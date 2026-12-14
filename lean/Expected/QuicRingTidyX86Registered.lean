import Expected.QuicRingTidyScope
import Expected.QuicRingTidyX86Bytes
import Expected.QuicRingTidyX86Lease

noncomputable section
namespace Quic.RingTidy.Registered

open Quic.Baseline Quic.Put24.Contract

inductive X86OS where | linux | windows | macos
def X86OS.profile : X86OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

def ordinaryX86 (i : X86.Instr) : Bool :=
  match i.op with
  | .mov .. | .bin .. | .shift .. | .jcc .. | .jmp (.rel _) | .ret => true
  | _ => false

def X86Timing : Prop :=
  ∀ (base : X86.Val) (a b : X86.Cpu) (retire : Nat) (cost : X86_64.TraceEvent → Nat),
    X86_64.ExecutionEntry base a → X86_64.ExecutionEntry base b → X86_64.PublicEqual a b →
    ∃ es fs t u, X86_64.Fetched base es a t ∧ X86_64.Fetched base fs b u ∧
      t.rip = a.mem.readSize .q a.regs.rsp ∧ u.rip = b.mem.readSize .q b.regs.rsp ∧
      Duration retire cost es = Duration retire cost fs

def x86 (os : X86OS) : Scope where
  image := X86_64.byteImage
  statusAndReturn := X86_64.TightLinkedExecutionExpected os.profile
  output := X86_64.ByteCorrespondenceExpected
  bounds := X86_64.ObservedDataLeaseExpected
  observations := X86_64.TraceNoninterferenceExpected
  disclosure := PortableDisclosure
  timing := X86Timing
  noExternalEffects := (X86_64.encoding.map Prod.snd).all ordinaryX86 = true

def LinuxX86Expected : Prop := Equal (requirements (x86 .linux))
def WindowsX86Expected : Prop := Equal (requirements (x86 .windows))
def MacosX86Expected : Prop := Equal (requirements (x86 .macos))

end Quic.RingTidy.Registered
