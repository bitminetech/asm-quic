import Expected.QuicExpandLabelX86Outer

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86
open Quic.HeapFree.Registered (Access Event)

/-- A single memory operation is contained in one supplied range. -/
def Covered (lo : Val) (size : Nat) (addr : Val) (bytes : Nat) : Prop :=
  ∀ i < bytes, canonical (atByte addr i) = true ∧ within lo size (atByte addr i)

def DataOK (s : Cpu) (op : Access) (a : Val) (n : Nat) : Prop :=
  match op with
  | .write => Covered (atByte (bottom s) 856) 576 a n ∨ Covered s.regs.r10 s.regs.r9.toNat a n
  | .read => Covered (atByte (bottom s) 856) 584 a n ∨
      Covered s.regs.rdi 32 a n ∨ Covered s.regs.rsi s.regs.rdx.toNat a n ∨
      Covered s.regs.rcx s.regs.r8.toNat a n

def BodyOK (base : Val) (s : Cpu) (e : Event) : Prop :=
  Covered base 530 e.pc e.width ∧ ∀ op ∈ e.data, DataOK s op.1 op.2.1 op.2.2

def CopyOK (base : Val) (s : Cpu) (e : Quic.Copy.X86_64.Event) : Prop :=
  Covered (copyPC base) 11 e.fetch.address e.fetch.bytes ∧
    (∀ a ∈ e.read, DataOK s .read a.address a.bytes) ∧
    (∀ a ∈ e.write, DataOK s .write a.address a.bytes)

def Safe (base : Val) (s : Cpu) : Segment → Prop
  | .body xs => ∀ e ∈ xs, BodyOK base s e
  | .copy xs => ∀ e ∈ xs, CopyOK base s e

end Quic.ExpandLabel.X86_64
