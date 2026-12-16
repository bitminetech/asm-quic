import Proofs.RISCV64Resident
import Proofs.QuicStreamResetLocalRISCV64Steps
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section
namespace Quic.StreamResetLocal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
theorem fetch_at {load : Load .linuxRV} {a : Invocation} {s : RAMMachine} {off : Nat}
    (entry : Loaded load a) (frame : CallFrame a s)
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off)) :
    (fetch ()).run s = .ok
      (if isRVC (halfword off) then .F_RVC (halfword off) else .F_Base (imageWord off)) s := by
  let address := load.actualEntry + BitVec.ofNat 64 off
  have even : address.toNat % 2 = 0 := by
    have aligned := entry.codeAligned.1
    have offAligned := site_even site
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨_, compressed, _⟩ := entry.live s frame
  have grant := entry.wrapperFetch s frame off site
  simpa only [imageWord] using fetch_from_mapping address (halfword off) (halfword (off+2))
    pc (halfword_aligned_of_toNat address even) compressed ⟨grant.word, grant.low, grant.upper⟩

theorem retire_at {load : Load .linuxRV} {a : Invocation} {s after : RAMMachine} {off : Nat}
    (entry : Loaded load a) (frame : CallFrame a s)
    (site : off ∈ rvSites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off))
    (ins : instruction) (next : Address)
    (decode :
      (if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
        else encdec_backwards (imageWord off)).run s = .ok ins s)
    (effect : (executeLeaf ins).run
      (put s .nextPC (load.actualEntry + BitVec.ofNat 64 off + BitVec.ofNat 64 (instructionWidth off))) =
        .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    retire.run s = .ok true (put after .PC next) := by
  have f := fetch_at entry frame site pc
  cases c : isRVC (halfword off)
  · simp only [c, Bool.false_eq_true, if_false] at f decode
    simp only [instructionWidth, c, Bool.false_eq_true, if_false] at effect
    exact retire_base executeLeaf _ _ _ next pc f decode effect atNext
  · simp only [c, if_true] at f decode
    simp only [instructionWidth, c, if_true] at effect
    exact retire_compressed executeLeaf _ _ _ next pc f decode effect atNext

theorem CallFrame.keep {s : Invocation} {t : RAMMachine} (h : CallFrame s t) (q : Register)
    (hs : ¬ LocalScratch q) (h1 : q ≠ .x1) (h2 : q ≠ .x2) :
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
    (ctl : ∀ q, ¬ LocalScratch q → q ≠ .x1 → q ≠ .x2 → t.regs.get? q = u.regs.get? q)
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
    Stable s.footprint s.initial t := by
  refine ⟨?_, h.2, h.retains⟩
  intro q hs
  by_cases h1 : q = .x1
  · subst q; exact x1.symm
  by_cases h2 : q = .x2
  · subst q; exact x2.symm
  exact h.keep q hs h1 h2

theorem CallFrame.scratch {s : Invocation} {t : RAMMachine} (h : CallFrame s t)
    (q : Register) (val : RegisterType q) (hs : LocalScratch q)
    (x1 : (t.regs.get? .x1).isSome) (x2 : (t.regs.get? .x2).isSome) :
    CallFrame s (put t q val) := by
  have k (r : Register) (hr : ¬ LocalScratch r) :
      t.regs.get? r = (put t q val).regs.get? r :=
    (read_put_other _ _ _ _ (show r ≠ q from fun eq => hr (eq.symm ▸ hs))).symm
  exact h.transport (fun r hr _ _ => k r hr) (fun _ _ => rfl) (.refl t)
    (by rwa [← k .x1 (by simp [LocalScratch,ScratchRegister])])
    (by rwa [← k .x2 (by simp [LocalScratch,ScratchRegister])])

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
  have h1 := h.1 .x1 (by simp [LocalScratch,ScratchRegister])
  have h2 := h.1 .x2 (by simp [LocalScratch,ScratchRegister])
  rw [read_put_other _ _ _ _ (by decide : Register.x1 ≠ .x2),read_put] at h1
  rw [read_put] at h2
  rw [← h1,← h2]; exact ⟨rfl,rfl⟩

theorem CallFrame.trans {a : Invocation} {s t : RAMMachine} (h : CallFrame a s)
    (f : ResidentFrame a.footprint s t) : CallFrame a t :=
  h.transport (fun r hr _ _ => f.1 r (fun x => hr (Or.inl x))) f.2 f.retains
    (by rw [← f.1 .x1 (by simp [LocalScratch,ScratchRegister])]; exact h.present.1)
    (by rw [← f.1 .x2 (by simp [LocalScratch,ScratchRegister])]; exact h.present.2)

theorem CallFrame.pc {a : Invocation} {s : RAMMachine} (h : CallFrame a s)
    (v : Address) : CallFrame a (put s .PC v) :=
  h.trans (resident_put _ _ _ _ (by simp [LocalScratch,ScratchRegister]))

def xreg : Nat → Register
  | 2 => .x2
  | 5 => .x5
  | 6 => .x6
  | 7 => .x7
  | 10 => .x10
  | 11 => .x11
  | 12 => .x12
  | 13 => .x13
  | 14 => .x14
  | 31 => .x31
  | _ => .x1

private theorem xreg_word (n : Nat) : RegisterType (xreg n) = Address := by
  unfold xreg
  split <;> rfl

def word (n : Nat) (v : Address) : RegisterType (xreg n) := cast (xreg_word n).symm v

set_option linter.unusedSimpArgs false

theorem xregRead (s : RAMMachine) (n : Nat)
    (known : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 31)
    (v : Address) (h : s.regs.get? (xreg n) = some (word n v)) :
    (rX_bits (r (BitVec.ofNat 5 n))).run s = .ok v s := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]; exact run_read _ _ _ h)

theorem xregWrite (s : RAMMachine) (n : Nat)
    (known : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 31)
    (v : Address) :
    (wX_bits (r (BitVec.ofNat 5 n)) v).run s = .ok () (put s (xreg n) (word n v)) := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem addi (s : RAMMachine) (imm : BitVec 12) (rs : regidx) (rd : Nat) (v : Address)
    (known : rd = 1 ∨ rd = 2 ∨ rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12 ∨ rd = 13 ∨ rd = 14 ∨ rd = 31)
    (source : (rX_bits rs).run s = .ok v s) :
    (execute_ITYPE imm rs (r (BitVec.ofNat 5 rd)) .ADDI).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (v + sign_extend (m := 64) imm))) := by
  simp only [execute_ITYPE, run_bind, source, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem addReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : rd = 1 ∨ rd = 2 ∨ rd = 5 ∨ rd = 6 ∨ rd = 7 ∨ rd = 10 ∨ rd = 11 ∨ rd = 12 ∨ rd = 13 ∨ rd = 14 ∨ rd = 31)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .ADD).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x+y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl


theorem CallFrame.regWrite {a : Invocation} {s : RAMMachine} (h : CallFrame a s)
    (n : Nat) (known : n = 1 ∨ n = 2 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 31)
    (v : Address) : CallFrame a (put s (xreg n) (word n v)) := by
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.bookkeeping _ _ (Or.inl rfl) h.present.1 h.present.2
  · exact h.bookkeeping _ _ (Or.inr rfl) h.present.1 h.present.2
  all_goals exact h.scratch _ _ (by simp [xreg,LocalScratch,ScratchRegister]) h.present.1 h.present.2

end Quic.StreamResetLocal.RISCV64
