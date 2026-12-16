import Proofs.RISCV64Resident
import Proofs.QuicHandshakeCompleteRISCV64Memory

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem CallFrame.start (a : Invocation) : CallFrame a a.initial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl,.refl _⟩

theorem CallFrame.trans {a : Invocation} {s t : RAMMachine} (h : CallFrame a s)
    (f : ResidentFrame a.footprint s t) : CallFrame a t := by
  refine ⟨fun r hr => (h.1 r hr).trans (f.1 r ?_), (fun i hi => (h.2 i hi).trans (f.2 i hi)), h.retains.trans f.retains⟩
  intro scratch
  apply hr
  rcases scratch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [volatileReg]

theorem CallFrame.pc {a : Invocation} {s : RAMMachine} (h : CallFrame a s)
    (v : Address) : CallFrame a (put s .PC v) :=
  h.trans (resident_put _ _ _ _ (by simp [ScratchRegister]))

abbrev Known (n : Nat) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 31 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 28 ∨ n = 29 ∨ n = 30

def xreg : Nat → Register
  | 2 => .x2
  | 5 => .x5
  | 6 => .x6
  | 7 => .x7
  | 28 => .x28
  | 29 => .x29
  | 30 => .x30
  | 8 => .x8
  | 9 => .x9
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | 14 => .x14
  | 18 => .x18
  | 19 => .x19
  | 20 => .x20
  | 21 => .x21
  | 22 => .x22
  | 23 => .x23
  | 24 => .x24
  | 25 => .x25
  | 26 => .x26
  | 27 => .x27
  | 31 => .x31
  | _ => .x1

private theorem xreg_word (n : Nat) : RegisterType (xreg n) = Address := by
  unfold xreg
  split <;> rfl

def word (n : Nat) (v : Address) : RegisterType (xreg n) := cast (xreg_word n).symm v

set_option linter.unusedSimpArgs false

theorem xregRead (s : RAMMachine) (n : Nat)
    (known : Known n)
    (v : Address) (h : s.regs.get? (xreg n) = some (word n v)) :
    (rX_bits (r (BitVec.ofNat 5 n))).run s = .ok v s := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]; exact run_read _ _ _ h)

theorem xregWrite (s : RAMMachine) (n : Nat)
    (known : Known n)
    (v : Address) :
    (wX_bits (r (BitVec.ofNat 5 n)) v).run s = .ok () (put s (xreg n) (word n v)) := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem addi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : Known rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ADDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v + sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem addReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : Known rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .ADD).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x+y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl


theorem CallFrame.regWrite {a : Invocation} {s : RAMMachine} (h : CallFrame a s)
    (n : Nat) (known : Known n)
    (v : Address) : CallFrame a (put s (xreg n) (word n v)) := by
  refine ⟨?_, h.2,h.retains⟩
  intro r hr
  have hv : volatileReg (xreg n) := by
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [xreg, volatileReg]
  have ne : r ≠ xreg n := fun e => hr (e ▸ hv)
  rw [read_put_other _ _ _ _ ne]
  exact h.1 r hr

end Quic.HandshakeComplete.Machine.RISCV64
