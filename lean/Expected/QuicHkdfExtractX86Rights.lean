import Expected.QuicHkdfExtractX86Outer

namespace Quic.HkdfExtract.X86_64
open X86
open Quic.HeapFree.Registered (Access Event)

/-- A single memory operation is contained in one supplied range. -/
def Span (lo : Val) (size : Nat) (addr : Val) (bytes : Nat) : Prop :=
  ∀ i < bytes, canonical (atByte addr i) = true ∧ within lo size (atByte addr i)

def DataOK (s : Cpu) (op : Access) (a : Val) (n : Nat) : Prop :=
  match op with
  | .write => Span (atByte (bottom s) 840) 384 a n
  | .read => Span (atByte (bottom s) 840) 392 a n ∨
      (s.regs.rdi ≠ 0 ∧ Span s.regs.rdi 32 a n) ∨
      (s.regs.rsi ≠ 0 ∧ Span s.regs.rsi 32 a n)

def BodyOK (base : Val) (s : Cpu) (e : Event) : Prop :=
  Span base 371 e.pc e.width ∧ ∀ op ∈ e.data, DataOK s op.1 op.2.1 op.2.2

def ZeroOK (base : Val) (s : Cpu) (e : Quic.Zero.X86_64.Event) : Prop :=
  Span (zeroPC base) 11 e.fetch.address e.fetch.bytes ∧
    (∀ a ∈ e.read, DataOK s .read a.address a.bytes) ∧
    (∀ a ∈ e.write, DataOK s .write a.address a.bytes)

def CopyOK (base : Val) (s : Cpu) (e : Quic.Copy.X86_64.Event) : Prop :=
  Span (copyPC base) 11 e.fetch.address e.fetch.bytes ∧
    (∀ a ∈ e.read, DataOK s .read a.address a.bytes) ∧
    (∀ a ∈ e.write, DataOK s .write a.address a.bytes)

def Safe (base : Val) (s : Cpu) : Segment → Prop
  | .body xs => ∀ e ∈ xs, BodyOK base s e
  | .zero xs => ∀ e ∈ xs, ZeroOK base s e
  | .copy xs => ∀ e ∈ xs, CopyOK base s e

end Quic.HkdfExtract.X86_64
