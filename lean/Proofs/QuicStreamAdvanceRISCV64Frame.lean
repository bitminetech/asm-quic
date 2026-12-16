import Proofs.RISCV64Resident
import Proofs.QuicStreamAdvanceRISCV64Fetch

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
theorem CallFrame.keep {s : Invocation} {t : RAMMachine} (h : CallFrame s t) (q : Register)
    (hs : ¬ ScratchRegister q) (h1 : q ≠ .x1) (h2 : q ≠ .x2) :
    s.initial.regs.get? q = t.regs.get? q := by
  have frame := h.1 q hs
  rw [read_put_other _ _ _ _ h2, read_put_other _ _ _ _ h1] at frame
  exact frame

theorem CallFrame.start (s : Invocation) (x1 x2 : Address)
    (h1 : s.initial.regs.get? .x1 = some x1) (h2 : s.initial.regs.get? .x2 = some x2) :
    CallFrame s s.initial := by
  constructor
  · intro q _
    by_cases eq1 : q = .x1
    · subst q
      rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2), read_put, h1]
      simp [reg, h1]
    · by_cases eq2 : q = .x2
      · subst q
        rw [read_put, h2]
        simp [reg, h2]
      · rw [read_put_other _ _ _ _ eq2, read_put_other _ _ _ _ eq1]
  · intro _ _; rfl
  · intro _ h; exact h

theorem CallFrame.transport {s : Invocation} {t u : RAMMachine} (h : CallFrame s t)
    (ctl : ∀ q, ¬ ScratchRegister q → q ≠ .x1 → q ≠ .x2 → t.regs.get? q = u.regs.get? q)
    (mem : ∀ i, s.footprint i → t.mem[i]? = u.mem[i]?)
    (retains : RetainsRAM t u)
    (x1 : (u.regs.get? .x1).isSome) (x2 : (u.regs.get? .x2).isSome) : CallFrame s u := by
  constructor
  · intro q hs
    by_cases e1 : q = .x1
    · subst q
      rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2), read_put]
      unfold reg
      cases ht : u.regs.get? .x1 <;> simp_all
    · by_cases e2 : q = .x2
      · subst q
        rw [read_put]
        unfold reg
        cases ht : u.regs.get? .x2 <;> simp_all
      · rw [read_put_other _ _ _ _ e2, read_put_other _ _ _ _ e1, h.keep q hs e1 e2, ctl q hs e1 e2]
  · exact fun i hi => (h.2 i hi).trans (mem i hi)
  · intro i hi; exact retains i (h.retains i hi)

theorem CallFrame.protected {s : Invocation} {t : RAMMachine} (h : CallFrame s t)
    (x1 : t.regs.get? .x1 = s.initial.regs.get? .x1)
    (x2 : t.regs.get? .x2 = s.initial.regs.get? .x2) :
    ResidentFrame s.footprint s.initial t := by
  refine ⟨?_, h.2, h.retains⟩
  intro q hs
  by_cases h1 : q = .x1
  · subst q; exact x1.symm
  by_cases h2 : q = .x2
  · subst q; exact x2.symm
  exact h.keep q hs h1 h2

theorem CallFrame.scratch {s : Invocation} {t : RAMMachine} (h : CallFrame s t)
    (q : Register) (val : RegisterType q) (hs : ScratchRegister q)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    CallFrame s (put t q val) := by
  have k := controls_put_scratch t q val hs
  exact h.transport (fun r hr _ _ => k r hr) (fun _ _ => rfl) (.refl t)
    (by rwa [← k .x1 (by simp [ScratchRegister])])
    (by rwa [← k .x2 (by simp [ScratchRegister])])

theorem CallFrame.bookkeeping {s : Invocation} {t : RAMMachine} (h : CallFrame s t)
    (q : Register) (val : RegisterType q) (hs : q = .x1 ∨ q = .x2)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    CallFrame s (put t q val) := by
  refine h.transport (fun r _ a b => (read_put_other _ _ _ _ (hs.elim
    (fun h => h ▸ a) (fun h => h ▸ b))).symm) (fun _ _ => rfl) (.refl t) ?_ ?_
  · rcases hs with rfl | rfl
    · rw [read_put]; rfl
    · rwa [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2)]
  · rcases hs with rfl | rfl
    · rwa [read_put_other _ _ _ _ (by decide : Register.x2 ≠ .x1)]
    · rw [read_put]; rfl


theorem CallFrame.present {a : Invocation} {s : RAMMachine} (h : CallFrame a s) :
    (s.regs.get? .x1).isSome ∧ (s.regs.get? .x2).isSome := by
  have h1 := h.1 .x1 (by simp [ScratchRegister])
  have h2 := h.1 .x2 (by simp [ScratchRegister])
  rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2),read_put] at h1
  rw [read_put] at h2
  rw [← h1,← h2]; exact ⟨rfl,rfl⟩

theorem CallFrame.trans {a : Invocation} {s t : RAMMachine} (h : CallFrame a s)
    (f : ResidentFrame a.footprint s t) : CallFrame a t :=
  h.transport (fun r hr _ _ => f.1 r hr) f.2 f.retains
    (by rw [← f.1 .x1 (by simp [ScratchRegister])]; exact h.present.1)
    (by rw [← f.1 .x2 (by simp [ScratchRegister])]; exact h.present.2)

theorem CallFrame.pc {a : Invocation} {s : RAMMachine} (h : CallFrame a s)
    (v : Address) : CallFrame a (put s .PC v) :=
  h.trans (resident_put _ _ _ _ (by simp [ScratchRegister]))

def xreg : Nat → Register
  | 2 => .x2
  | 5 => .x5
  | 6 => .x6
  | 7 => .x7
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | _ => .x1

private theorem xreg_word (n : Nat) : RegisterType (xreg n) = Address := by
  unfold xreg
  split <;> rfl

def word (n : Nat) (v : Address) : RegisterType (xreg n) := cast (xreg_word n).symm v

set_option linter.unusedSimpArgs false

theorem xregRead (s : RAMMachine) (n : Nat)
    (known : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13)
    (v : Address) (h : s.regs.get? (xreg n) = some (word n v)) :
    (rX_bits (r (BitVec.ofNat 5 n))).run s = .ok v s := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]; exact run_read _ _ _ h)

theorem xregWrite (s : RAMMachine) (n : Nat)
    (known : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13)
    (v : Address) :
    (wX_bits (r (BitVec.ofNat 5 n)) v).run s = .ok () (put s (xreg n) (word n v)) := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem addi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : rd = 1 ∨ rd = 2 ∨ rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12 ∨ rd = 13)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ADDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v + sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem addReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : rd = 1 ∨ rd = 2 ∨ rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12 ∨ rd = 13)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .ADD).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x+y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl


theorem CallFrame.regWrite {a : Invocation} {s : RAMMachine} (h : CallFrame a s)
    (n : Nat) (known : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13)
    (v : Address) : CallFrame a (put s (xreg n) (word n v)) := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.bookkeeping _ _ (Or.inl rfl) h.present.1 h.present.2
  · exact h.bookkeeping _ _ (Or.inr rfl) h.present.1 h.present.2
  all_goals exact h.scratch _ _ (by simp [xreg,ScratchRegister]) h.present.1 h.present.2

end Quic.StreamAdvance.RISCV64
