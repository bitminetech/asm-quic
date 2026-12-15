import Expected.QuicTPIntBaseline
import Expected.QuicTPIntX86_64Linked
import Expected.QuicTPIntX86_64Path
import Expected.QuicTPIntX86_64Trace
import Expected.QuicTPIntX86_64Control

namespace Quic.TPInt.X86_64.RegisteredTarget
open Quic.TPInt.Registered
open X86

structure Call (p : Profile) where
  s : Cpu
  load : Load (registered p)
  lease : Lease
  entry : CallEntry load.base s
  target : s.mem.readSize .q s.regs.rsp = load.ret
  away : Away load.base (s.mem.readSize .q s.regs.rsp)
  rights : Geometry load lease s.regs.rsp s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx
    bytes Quic.Vlen.X86_64.bytes Quic.Vput.X86_64.bytes
  code : Binding load bytes Quic.Vlen.X86_64.bytes Quic.Vput.X86_64.bytes
    s.mem.read lease.executable

def inputs {p} (a : Call p) : Inputs :=
  ⟨a.s.mem.readSize .q a.s.regs.rdi,a.s.mem.readSize .q a.s.regs.rsi,a.s.mem.readSize .q a.s.regs.rdx,
    a.entry.idBound,a.entry.width.valueBound⟩

def frame (s t : Cpu) (n : Nat) := ∀ q, (∀ j < 160, q ≠ address (stackBase s) j) →
    (∀ j < n, q ≠ address s.regs.rcx j) → t.mem.read q = s.mem.read q

def model (p : Profile) : Model (registered p) where
  image := bytes
  linked := X86_64LinkedExpected
  Call := Call p
  State := Cpu
  Trace := List Val × Trace
  cfg := inputs
  start := Call.s
  step := fun a => advance a.load.base
  stop := fun a u => u.rip = a.s.mem.readSize .q a.s.regs.rsp
  abi := fun a t =>
    let s := a.s
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧ t.flags.df = false ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
    t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15
  status := fun t => some t.regs.rax
  unchanged := fun a t => frame a.s t 0 ∧
    ∀ i < 32, t.mem.read (address a.s.regs.rcx i) = a.s.mem.read (address a.s.regs.rcx i)
  published := fun a t wire =>
    frame a.s t (8+wire.length) ∧
    t.mem.readSize .q a.s.regs.rcx = BitVec.ofNat 64 wire.length ∧
    ∀ i (hi : i < wire.length), t.mem.read (address (a.s.regs.rcx+8) i) = wire[i].toBitVec
  checked := fun a t o =>
    CallRun a.load.base a.s t (expectedWire a.s a.entry) ∧
    CallControl a.load.base a.s t (expectedWire a.s a.entry) o.1 ∧ Seen a.load.base a.s t o.2
  count := fun o => o.1.length
  samePublic := fun a b => a.load.base = b.load.base ∧ PublicEquivalent a.s b.s

def expected (p : Profile) := requirements (model p)

def LinuxBaseline : Prop := Quic.Baseline.Equal (expected .linux)
def MacosBaseline : Prop := Quic.Baseline.Equal (expected .macos)
def WindowsBaseline : Prop := Quic.Baseline.Equal (expected .windows)

end Quic.TPInt.X86_64.RegisteredTarget
