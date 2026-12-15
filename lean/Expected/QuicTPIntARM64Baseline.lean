import Expected.QuicTPIntBaseline
import Expected.QuicTPIntARM64Linked
import Expected.QuicTPIntARM64Path

namespace Quic.TPInt.ARM64.RegisteredTarget
open Quic.TPInt.Registered
open Arm64

def body : List UInt8 := (words.flatMap Program.wordToBytesLE).map (fun b => UInt8.ofNat b.toNat)

structure Call (p : Profile) where
  s : State
  load : Load (registered p)
  lease : Lease
  entry : CallEntry load.base s
  target : ptr s 30 = load.ret
  away : Away load.base (ptr s 30)
  rights : Geometry load lease s.sp (ptr s 0) (ptr s 1) (ptr s 2) (ptr s 3)
    body Quic.Vlen.ARM64.imageBytes Quic.Vput.ARM64.imageBytes
  code : Binding load body Quic.Vlen.ARM64.imageBytes Quic.Vput.ARM64.imageBytes
    s.mem.read8 lease.executable

def inputs {p} (a : Call p) : Inputs :=
  ⟨a.s.mem.read64 (ptr a.s 0),a.s.mem.read64 (ptr a.s 1),a.s.mem.read64 (ptr a.s 2),
    a.entry.idBound,a.entry.valueBound⟩

def model (p : Profile) : Model (registered p) where
  image := body
  linked := ARM64LinkedExpected
  Call := Call p
  State := State
  Trace := CallObservation
  cfg := inputs
  start := Call.s
  step := fun _ => advance
  stop := fun a u => u.pc = ptr a.s 30
  abi := fun a t => t.pc = ptr a.s 30 ∧ t.status = .Running ∧ t.sp = a.s.sp ∧
    ∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 30 → ptr t i = ptr a.s i
  status := fun t => some (ptr t 0)
  unchanged := fun a t => ∀ q, ¬ InSpan q (stackBase a.s) 176 → t.mem.cells q = a.s.mem.cells q
  published := fun a t wire =>
    t.mem.read64 (ptr a.s 3) = BitVec.ofNat 64 wire.length ∧
    (∀ i (hi : i < wire.length), t.mem.read8 (copyAt (ptr a.s 3+8) i) = wire[i].toBitVec) ∧
    (∀ q, ¬ InSpan q (stackBase a.s) 176 → ¬ InSpan q (ptr a.s 3) (8+wire.length) →
      t.mem.cells q = a.s.mem.cells q)
  checked := fun a t o => CallObserved a.load.base a.s a.entry o ∧
    ∃ v u r b c d f g h, CallExecution a.load.base a.s a.entry v u r b c d f g h t o.width o.finish
  count := CallObservation.count
  samePublic := fun a b => a.load.base = b.load.base ∧ PublicEquivalent a.s b.s

def expected (p : Profile) := requirements (model p)

def LinuxBaseline : Prop := Quic.Baseline.Equal (expected .linux)
def MacosBaseline : Prop := Quic.Baseline.Equal (expected .macos)
def WindowsBaseline : Prop := Quic.Baseline.Equal (expected .windows)

end Quic.TPInt.ARM64.RegisteredTarget
