import Expected.QuicOnLossTimerRISCV64Platform
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicOnLossTimerRISCV64Fetch

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

abbrev buffers (a : Invocation) := a.b

def duringCall (r : Register) :=
  volatileReg r ∨
    r ∈ [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24]

/-- The nested timer spills saved registers even when one of the scans
    skipped the assignment of a new best space. -/
def Present (a : Invocation) (s : RAMMachine) : Prop :=
  ∀ r ∈ [Register.x18,.x19,.x20], (a.initial.regs.get? r).isSome → (s.regs.get? r).isSome

theorem Present.transport {a : Invocation} {s t : RAMMachine} (prior : Present a s)
    (kept : ∀ r ∈ [Register.x18,.x19,.x20], s.regs.get? r = t.regs.get? r) : Present a t := by
  intro r hr start
  rw [← kept r hr]
  exact prior r hr start

structure CallFrame (a : Invocation) (s : RAMMachine) : Prop where
  regs : ∀ r, ¬ duringCall r → a.initial.regs.get? r = s.regs.get? r
  ram : ∀ i, a.footprint i → a.initial.mem[i]? = s.mem[i]?
  retains : RetainsRAM a.initial s
  present : Present a s

theorem CallFrame.platform {a : Invocation} {s : RAMMachine}
    (f : CallFrame a s) : PlatformFrame a s := by
  refine ⟨fun r hr => f.regs r ?_,f.ram,f.retains⟩
  intro bad
  apply hr
  rcases bad with tmp|tmp
  · exact .inl tmp
  right
  simp at tmp
  rcases tmp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem Loaded.alignment {load : Load .linuxRV} {a : Invocation}
    (e : Loaded load a) : load.actualEntry.toNat % 4 = 0 := by
  rw [← e.located.entry]
  exact e.aligned

theorem CallFrame.start (a : Invocation) : CallFrame a a.initial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, .refl _,fun _ _ h => h⟩

variable {a : Invocation} {s t : RAMMachine}

theorem CallFrame.trans (f : CallFrame a s) (h : ResidentFrame a.footprint s t) :
    CallFrame a t :=
  ⟨fun r hr => (f.regs r hr).trans (h.1 r fun h => hr (.inl (.inl h))),
    fun i hi => (f.ram i hi).trans (h.2 i hi), fun i hi => h.retains i (f.retains i hi),
    f.present.transport (by
      intro r hr
      apply h.regs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl <;> simp [ScratchRegister])⟩

theorem CallFrame.update (f : CallFrame a s) (r : Register) (v : RegisterType r)
    (ok : duringCall r ∨ a.initial.regs.get? r = some v) :
    CallFrame a (put s r v) := by
  have live : Present a (put s r v) := by
    intro q hq start
    by_cases same : q = r
    · subst q
      rw [read_put]
      rfl
    · rw [read_put_other _ _ _ _ same]
      exact f.present q hq start
  refine ⟨?_, f.ram, f.retains, live⟩
  intro q hq
  by_cases same : q = r
  · subst q
    rw [read_put]
    exact ok.resolve_left hq
  · rw [read_put_other _ _ _ _ same]
    exact f.regs q hq

theorem CallFrame.pc (f : CallFrame a s) (v : Address) : CallFrame a (put s .PC v) :=
  f.update _ _ (.inl (by simp [duringCall, volatileReg, ScratchRegister]))

theorem CallFrame.next (f : CallFrame a s) (v : Address) : CallFrame a (put s .nextPC v) :=
  f.update _ _ (.inl (by simp [duringCall, volatileReg, ScratchRegister]))

abbrev r : BitVec 5 → regidx := .Regidx
def ValidReg (n : Nat) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
  n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨
  n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31

def xreg : Nat → Register
  | 2 => .x2
  | 5 => .x5
  | 6 => .x6
  | 7 => .x7
  | 8 => .x8
  | 9 => .x9
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | 14 => .x14
  | 15 => .x15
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
  | 28 => .x28
  | 29 => .x29
  | 30 => .x30
  | 31 => .x31
  | _ => .x1

private theorem xreg_word (n : Nat) : RegisterType (xreg n) = Address := by
  unfold xreg
  split <;> rfl

def word (n : Nat) (v : Address) : RegisterType (xreg n) := cast (xreg_word n).symm v

set_option linter.unusedSimpArgs false

theorem xregRead (s : RAMMachine) (n : Nat)
    (known : ValidReg n)
    (v : Address) (h : s.regs.get? (xreg n) = some (word n v)) :
    (rX_bits (r (BitVec.ofNat 5 n))).run s = .ok v s := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]; exact run_read _ _ _ h)

theorem xregWrite (s : RAMMachine) (n : Nat)
    (known : ValidReg n)
    (v : Address) :
    (wX_bits (r (BitVec.ofNat 5 n)) v).run s = .ok () (put s (xreg n) (word n v)) := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem addi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : ValidReg rd)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ADDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v + sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem addReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .ADD).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x+y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

end Quic.OnLossTimer.RISCV64
