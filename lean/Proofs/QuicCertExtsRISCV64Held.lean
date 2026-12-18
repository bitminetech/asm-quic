import Proofs.QuicCertExtsRISCV64Borrow

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



structure Kept (s t : RAMMachine) : Prop where
  base : ∀ v, HasWord s 9 v → HasWord t 9 v
  pos : ∀ v, HasWord s 18 v → HasWord t 18 v
  stop : ∀ v, HasWord s 19 v → HasWord t 19 v
  out : ∀ v, HasWord s 21 v → HasWord t 21 v
  table : ∀ v, HasWord s 22 v → HasWord t 22 v
  limit : ∀ v, HasWord s 20 v → HasWord t 20 v
  oid : ∀ v, HasWord s 23 v → HasWord t 23 v
  width : ∀ v, HasWord s 24 v → HasWord t 24 v
  critical : ∀ v, HasWord s 25 v → HasWord t 25 v
  packed : ∀ v, HasWord s 26 v → HasWord t 26 v
  sp : ∀ v, HasWord s 2 v → HasWord t 2 v

theorem Kept.chain {u : RAMMachine} (x : Kept s t) (y : Kept t u) : Kept s u :=
  ⟨fun v h => y.base v (x.base v h),
   fun v h => y.pos v (x.pos v h),
   fun v h => y.stop v (x.stop v h),
   fun v h => y.out v (x.out v h),
   fun v h => y.table v (x.table v h),
   fun v h => y.limit v (x.limit v h),
   fun v h => y.oid v (x.oid v h),
   fun v h => y.width v (x.width v h),
   fun v h => y.critical v (x.critical v h),
   fun v h => y.packed v (x.packed v h),
   fun v h => y.sp v (x.sp v h)⟩

theorem Kept.live {off pc : Nat} (x : Kept s t) (h : Live a s off)
    (atPC : t.regs.get? .PC = some (address a.b.entry pc)) (f : Framed a t)
    (bank : Bank a (bytes a t)) : Live a t pc :=
  ⟨atPC,f,x.sp _ h.stack,bank,x.out _ h.out⟩

theorem Kept.ready {off pc i n : Nat} (x : Kept s t) (h : Ready a s off i n)
    (live : Live a t pc) : Ready a t pc i n :=
  ⟨live,x.base _ h.base,x.pos _ h.pos,x.stop _ h.stop,x.table _ h.table⟩

theorem Kept.der {j : Site} {i : Nat} {bs : List UInt8} (r : Resumed a s t j i bs) :
    Kept s t := by
  constructor
  · intro v h
    change t.regs.get? .x9 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x18 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x19 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x21 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x22 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x20 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x23 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x24 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x25 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x26 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h
  · intro v h
    change t.regs.get? .x2 = some v
    rw [←r.kept _ (by simp [ScratchRegister])]
    exact h

structure Prepared (a : Invocation) (s t : RAMMachine) (pc i n : Nat) : Prop where
  live : Live a t pc
  kept : Kept s t
  args : Arguments .linuxRV a.b (bytes a t) i n
  memory : bytes a t = descriptor .linuxRV a.b (bytes a s) i n

end Quic.CertExts.RISCV64
