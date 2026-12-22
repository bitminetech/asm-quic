import Proofs.QuicActionRISCV64Steps

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {x : Guest} {s t u : RAMMachine}

def ContextFrame (s t : RAMMachine) : Prop :=
  {t with regs := s.regs, mem := s.mem} = s

theorem compose (a : ContextFrame s t) (b : ContextFrame t u) : ContextFrame s u := by
  unfold ContextFrame at a b ⊢
  exact (congrArg (fun v : RAMMachine => {v with regs := s.regs, mem := s.mem}) b).trans a

def Defined (s t : RAMMachine) :=
  ∀ r, (s.regs.get? r).isSome → (t.regs.get? r).isSome

theorem Defined.refl (s : RAMMachine) : Defined s s := fun _ h => h

theorem Defined.putReg (h : Defined s t) (q : Register) (v : RegisterType q) :
    Defined s (put t q v) := by
  intro r hr
  by_cases eq : r = q
  · subst r;rw [read_put];rfl
  · rw [read_put_other _ _ _ _ eq];exact h _ hr

theorem Defined.advance (h : Defined s t) (pc : Address) (q : Register) (v : RegisterType q) :
    Defined s (RISCV64.advance t pc q v) :=
  ((h.putReg .nextPC pc).putReg q v).putReg .PC pc

theorem Defined.moved (h : Defined s t) (pc : Address) : Defined s (RISCV64.moved t pc) :=
  (h.putReg .nextPC pc).putReg .PC pc

theorem Defined.stored (h : Defined s t) (pc a v : Address) : Defined s (RISCV64.stored t pc a v) := by
  apply Defined.putReg
  intro r hr
  rw [regsPatch]
  exact h.putReg .nextPC pc r hr

def CallFrame (s t : RAMMachine) := ContextFrame s t ∧ Defined s t

theorem CallFrame.trans (a : CallFrame s t) (b : CallFrame t u) : CallFrame s u :=
  ⟨compose a.1 b.1,fun r h => b.2 r (a.2 r h)⟩

theorem aligned {a : Address} (h : a.toNat % 8 = 0) (n : Nat) (hn : n % 8 = 0) :
    (address a n).toNat % 8 = 0 := by
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem loop (h : Entry l x) (f : Fr x s) (ptr : Address) (n : Nat)
    (bound : ptr.toNat + 8*n ≤ 2^64) (align : ptr.toNat % 8 = 0)
    (space : ∀ j < n, (address ptr (8*j),8) ∈ expectedWrites (key l x))
    (pc : s.regs.get? .PC = some (address l.actualEntry (if n = 0 then 50 else 40)))
    (pointer : s.regs.get? .x15 = some ptr)
    (remaining : s.regs.get? .x13 = some (BitVec.ofNat 64 (8*n))) :
    ∃ t, Walk (continuation l) (loopTrace l.actualEntry ptr n) s t ∧ Fr x t ∧
      t.regs.get? .PC = some (address l.actualEntry 50) ∧
      (view x t).byteAt = clear (view x s).byteAt ptr (8*n) ∧
      t.regs.get? .x5 = s.regs.get? .x5 ∧ t.regs.get? .x7 = s.regs.get? .x7 ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x12 = s.regs.get? .x12 ∧
      CallFrame s t := by
  induction n generalizing ptr s with
  | zero => exact ⟨s, .done s, f, pc, (clearZero _ _).symm,rfl,rfl,rfl,rfl,rfl,Defined.refl _⟩
  | succ n ih =>
    have store : (ptr, 8) ∈ expectedWrites (key l x) := by simpa [address0] using space 0 (by omega)
    have hv : (Region.mk ptr 8).Valid := by change ptr.toNat + 8 ≤ 2^64; omega
    let a := stored s (address l.actualEntry 44) (x.physical ptr) 0
    let b := advance a (address l.actualEntry 46) .x15 (ptr + 8)
    let c := advance b (address l.actualEntry 48) .x13 (BitVec.ofNat 64 (8*n))
    let d := moved c (address l.actualEntry (if n = 0 then 50 else 40))
    have fa : Fr x a := Fr.stored f h _ _ _ store
    have fb : Fr x b := Fr.advance fa _ _ _ (by simp [ScratchRegister])
    have fc : Fr x c := Fr.advance fb _ _ _ (by simp [ScratchRegister])
    have fd : Fr x d := Fr.moved fc _
    have s40 := step40 h f pc pointer (by rw [address0]; exact store) (by rw [address0]; exact align)
    rw [address0] at s40
    have ap : a.regs.get? .x15 = some ptr := by
      simp [a,stored,regsPatch,put,Std.ExtDHashMap.get?_insert,pointer]
    have br : b.regs.get? .x13 = some (BitVec.ofNat 64 (8*(n+1))) := by
      simp [b,a,advance,stored,regsPatch,put,Std.ExtDHashMap.get?_insert,remaining]
    have s44 := step44 h fa (read_put _ _ _) ap
    have s46 := step46 h fb (read_put _ _ _) br
    have reduce : BitVec.ofNat 64 (8*(n+1)) - 8 = BitVec.ofNat 64 (8*n) := by
      rw [Nat.mul_succ, BitVec.ofNat_add]; bv_omega
    rw [reduce] at s46
    have cr : c.regs.get? .x13 = some (BitVec.ofNat 64 (8*n)) := by
      simp [c,advance,put,Std.ExtDHashMap.get?_insert]
    have s48 := step48 h fc (read_put _ _ _) cr
    have cond : (if branchCond (BitVec.ofNat 64 (8*n)) 0 .BNE then 40 else 50 : Nat) =
        (if n = 0 then 50 else 40) := by
      have eq : BitVec.ofNat 64 (8*n) = 0 ↔ n = 0 := by
        rw [BitVec.toNat_eq, BitVec.toNat_ofNat]
        change (8*n) % 2^64 = 0 ↔ _
        omega
      by_cases z : n = 0 <;> simp [branchCond, eq, z]
      exact fun e => z (eq.mp e)
    rw [cond] at s48
    have run := ((s40.append s44).append s46).append s48
    have next : d.regs.get? .x15 = some (address ptr 8) := by
      simp [d,c,b,moved,advance,put,Std.ExtDHashMap.get?_insert,address]
    have rem : d.regs.get? .x13 = some (BitVec.ofNat 64 (8*n)) := by
      simp [d,moved,put,Std.ExtDHashMap.get?_insert,cr]
    have bnd : (address ptr 8).toNat + 8*n ≤ 2^64 := by
      by_cases e : n = 0
      · subst n; have := (address ptr 8).isLt; omega
      rw [addressNat (by omega)]; omega
    have stores : ∀ j < n, (address (address ptr 8) (8*j), 8) ∈ expectedWrites (key l x) := by
      intro j hj
      rw [address_assoc, show 8 + 8*j = 8*(j+1) by omega]
      exact space (j+1) (by omega)
    obtain ⟨z, run', rz, pz, mz, r5, r7, r10, r12, frame⟩ :=
      ih fd _ bnd (aligned align 8 (by decide)) stores (read_put _ _ _) next rem
    refine ⟨z, run.append run', rz, pz, ?_, ?_, ?_, ?_, ?_, CallFrame.trans (t:=d) ⟨rfl,by
      apply Defined.moved
      apply Defined.advance
      apply Defined.advance
      apply Defined.stored
      exact Defined.refl _⟩ frame⟩
    · have changed : (view x d).byteAt = writeWord (view x s).byteAt ptr 0 := effects h _ _ store hv s
      rw [mz, changed, Nat.mul_succ, Nat.add_comm (8*n)]
      exact clearStep _ _ _ (by omega)
    all_goals simp only [r5,r7,r10,r12,d,c,b,a,moved,advance,stored,put,regsPatch,
      Std.ExtDHashMap.get?_insert] <;> simp

end Quic.Action.RISCV64
