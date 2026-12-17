import Proofs.QuicShellWaitRISCV64Calc
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}




open Quic.ShellWait (delay)

theorem remaining (e : Loaded c l p s) (h : At c p s u 13 74) (d now : Word)
    (divisor : u.regs.get? .x7 = some 1000000) (scale : u.regs.get? .x28 = some 1000)
    (arg : u.regs.get? .x9 = some p.arg) (dl : u.regs.get? .x18 = some d)
    (v : u.regs.get? .x5 = some now) :
    ∃ t, Segment (engine c p) p.ret u (Wait.subtractPlan p .linuxRV ++
      (if d < now then Wait.expiredPlan p .linuxRV else [])) t ∧
      At c p s t 13 84 ∧ t.regs.get? .x9 = some p.arg ∧
      t.regs.get? .x7 = some 1000000 ∧ t.regs.get? .x28 = some 1000 ∧
      t.regs.get? .x29 = some (BitVec.ofNat 64 (d.toNat - now.toNat)) := by
  by_cases lt : d.toNat < now.toNat
  · rw [if_pos (show d < now from lt)]
    have ord : d.toNat < now.toNat := lt
    have test : zopz0zKzJ_u d now = false := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt];omega
    obtain ⟨seg1,at1⟩ := step74 e h d dl now v
    let t1 := update p u 74 4 .x29 (d-now)
    have r18at1 : t1.regs.get? .x18 = some d :=
      (updateOther p u 74 4 .x29 .x18 (d-now) (by decide) (by decide) (by decide)).trans dl
    have r5at1 : t1.regs.get? .x5 = some now :=
      (updateOther p u 74 4 .x29 .x5 (d-now) (by decide) (by decide) (by decide)).trans v
    have r9at1 : t1.regs.get? .x9 = some p.arg :=
      (updateOther p u 74 4 .x29 .x9 (d-now) (by decide) (by decide) (by decide)).trans arg
    have r7at1 : t1.regs.get? .x7 = some 1000000 :=
      (updateOther p u 74 4 .x29 .x7 (d-now) (by decide) (by decide) (by decide)).trans divisor
    have r28at1 : t1.regs.get? .x28 = some 1000 :=
      (updateOther p u 74 4 .x29 .x28 (d-now) (by decide) (by decide) (by decide)).trans scale
    have r29at1 : t1.regs.get? .x29 = some (d-now) :=
      updateHit p u 74 4 .x29 (d-now) (by decide)
    obtain ⟨seg2,at2⟩ := skip78 e at1 d r18at1 now r5at1 test
    let t2 := branch p t1 78 4 82 false
    have r18at2 : t2.regs.get? .x18 = some d :=
      (branchOther p t1 78 4 82 false .x18 (by decide) (by decide)).trans r18at1
    have r5at2 : t2.regs.get? .x5 = some now :=
      (branchOther p t1 78 4 82 false .x5 (by decide) (by decide)).trans r5at1
    have r9at2 : t2.regs.get? .x9 = some p.arg :=
      (branchOther p t1 78 4 82 false .x9 (by decide) (by decide)).trans r9at1
    have r7at2 : t2.regs.get? .x7 = some 1000000 :=
      (branchOther p t1 78 4 82 false .x7 (by decide) (by decide)).trans r7at1
    have r28at2 : t2.regs.get? .x28 = some 1000 :=
      (branchOther p t1 78 4 82 false .x28 (by decide) (by decide)).trans r28at1
    have r29at2 : t2.regs.get? .x29 = some (d-now) :=
      (branchOther p t1 78 4 82 false .x29 (by decide) (by decide)).trans r29at1
    obtain ⟨seg3,at3⟩ := step82 e at2
    let t3 := update p t2 82 2 .x29 0
    have r18at3 : t3.regs.get? .x18 = some d :=
      (updateOther p t2 82 2 .x29 .x18 0 (by decide) (by decide) (by decide)).trans r18at2
    have r5at3 : t3.regs.get? .x5 = some now :=
      (updateOther p t2 82 2 .x29 .x5 0 (by decide) (by decide) (by decide)).trans r5at2
    have r9at3 : t3.regs.get? .x9 = some p.arg :=
      (updateOther p t2 82 2 .x29 .x9 0 (by decide) (by decide) (by decide)).trans r9at2
    have r7at3 : t3.regs.get? .x7 = some 1000000 :=
      (updateOther p t2 82 2 .x29 .x7 0 (by decide) (by decide) (by decide)).trans r7at2
    have r28at3 : t3.regs.get? .x28 = some 1000 :=
      (updateOther p t2 82 2 .x29 .x28 0 (by decide) (by decide) (by decide)).trans r28at2
    have r29at3 : t3.regs.get? .x29 = some 0 :=
      updateHit p t2 82 2 .x29 0 (by decide)
    refine ⟨t3,(seg1.append (seg2.append (seg3))),at3,r9at3,r7at3,r28at3,?_⟩
    rw [r29at3]
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt ord)];rfl
  · rw [if_neg (show ¬d < now from lt)]
    have ord : now.toNat ≤ d.toNat := Nat.le_of_not_gt lt
    have test : zopz0zKzJ_u d now = true := by
      simp [zopz0zKzJ_u,Sail.BitVec.toNatInt];omega
    obtain ⟨seg1,at1⟩ := step74 e h d dl now v
    let t1 := update p u 74 4 .x29 (d-now)
    have r18at1 : t1.regs.get? .x18 = some d :=
      (updateOther p u 74 4 .x29 .x18 (d-now) (by decide) (by decide) (by decide)).trans dl
    have r5at1 : t1.regs.get? .x5 = some now :=
      (updateOther p u 74 4 .x29 .x5 (d-now) (by decide) (by decide) (by decide)).trans v
    have r9at1 : t1.regs.get? .x9 = some p.arg :=
      (updateOther p u 74 4 .x29 .x9 (d-now) (by decide) (by decide) (by decide)).trans arg
    have r7at1 : t1.regs.get? .x7 = some 1000000 :=
      (updateOther p u 74 4 .x29 .x7 (d-now) (by decide) (by decide) (by decide)).trans divisor
    have r28at1 : t1.regs.get? .x28 = some 1000 :=
      (updateOther p u 74 4 .x29 .x28 (d-now) (by decide) (by decide) (by decide)).trans scale
    have r29at1 : t1.regs.get? .x29 = some (d-now) :=
      updateHit p u 74 4 .x29 (d-now) (by decide)
    obtain ⟨seg2,at2⟩ := take78 e at1 d r18at1 now r5at1 test
    let t2 := branch p t1 78 4 84 true
    have r18at2 : t2.regs.get? .x18 = some d :=
      (branchOther p t1 78 4 84 true .x18 (by decide) (by decide)).trans r18at1
    have r5at2 : t2.regs.get? .x5 = some now :=
      (branchOther p t1 78 4 84 true .x5 (by decide) (by decide)).trans r5at1
    have r9at2 : t2.regs.get? .x9 = some p.arg :=
      (branchOther p t1 78 4 84 true .x9 (by decide) (by decide)).trans r9at1
    have r7at2 : t2.regs.get? .x7 = some 1000000 :=
      (branchOther p t1 78 4 84 true .x7 (by decide) (by decide)).trans r7at1
    have r28at2 : t2.regs.get? .x28 = some 1000 :=
      (branchOther p t1 78 4 84 true .x28 (by decide) (by decide)).trans r28at1
    have r29at2 : t2.regs.get? .x29 = some (d-now) :=
      (branchOther p t1 78 4 84 true .x29 (by decide) (by decide)).trans r29at1
    refine ⟨t2,(seg1.append (seg2)),at2,r9at2,r7at2,r28at2,?_⟩
    rw [r29at2]
    congr 1;apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,BitVec.toNat_sub, Nat.mod_eq_of_lt (show d.toNat-now.toNat < 2^64 by omega),show 2^64-now.toNat+d.toNat = d.toNat-now.toNat+2^64 by omega,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)

theorem clamp (e : Loaded c l p s) (h : At c p s u 13 84) (d now : Word)
    (divisor : u.regs.get? .x7 = some 1000000) (scale : u.regs.get? .x28 = some 1000)
    (arg : u.regs.get? .x9 = some p.arg)
    (v : u.regs.get? .x29 = some (BitVec.ofNat 64 (d.toNat - now.toNat))) :
    ∃ t, Segment (engine c p) p.ret u (Wait.limitPlan p .linuxRV ++
      (if d.toNat - now.toNat < 60000000 then [] else Wait.clampPlan p .linuxRV)) t ∧
      At c p s t 13 98 ∧ t.regs.get? .x9 = some p.arg ∧
      t.regs.get? .x7 = some 1000000 ∧ t.regs.get? .x28 = some 1000 ∧
      t.regs.get? .x29 = some (BitVec.ofNat 64 (delay d now)) := by
  let diff := BitVec.ofNat 64 (d.toNat - now.toNat)
  have val : diff.toNat = d.toNat - now.toNat := Nat.mod_eq_of_lt (by omega)
  by_cases lt : d.toNat - now.toNat < 60000000
  · rw [if_pos lt]
    have test : zopz0zI_u diff 60000000 = true := by
      simp [zopz0zI_u,Sail.BitVec.toNatInt,val];omega
    obtain ⟨seg1,at1⟩ := step84 e h
    let t1 := update p u 84 4 .x30 59998208
    have r9at1 : t1.regs.get? .x9 = some p.arg :=
      (updateOther p u 84 4 .x30 .x9 59998208 (by decide) (by decide) (by decide)).trans arg
    have r7at1 : t1.regs.get? .x7 = some 1000000 :=
      (updateOther p u 84 4 .x30 .x7 59998208 (by decide) (by decide) (by decide)).trans divisor
    have r28at1 : t1.regs.get? .x28 = some 1000 :=
      (updateOther p u 84 4 .x30 .x28 59998208 (by decide) (by decide) (by decide)).trans scale
    have r29at1 : t1.regs.get? .x29 = some diff :=
      (updateOther p u 84 4 .x30 .x29 59998208 (by decide) (by decide) (by decide)).trans v
    have r30at1 : t1.regs.get? .x30 = some 59998208 :=
      updateHit p u 84 4 .x30 59998208 (by decide)
    obtain ⟨seg2,at2⟩ := step88 e at1 59998208 r30at1
    let t2 := update p t1 88 4 .x30 60000000
    have r9at2 : t2.regs.get? .x9 = some p.arg :=
      (updateOther p t1 88 4 .x30 .x9 60000000 (by decide) (by decide) (by decide)).trans r9at1
    have r7at2 : t2.regs.get? .x7 = some 1000000 :=
      (updateOther p t1 88 4 .x30 .x7 60000000 (by decide) (by decide) (by decide)).trans r7at1
    have r28at2 : t2.regs.get? .x28 = some 1000 :=
      (updateOther p t1 88 4 .x30 .x28 60000000 (by decide) (by decide) (by decide)).trans r28at1
    have r29at2 : t2.regs.get? .x29 = some diff :=
      (updateOther p t1 88 4 .x30 .x29 60000000 (by decide) (by decide) (by decide)).trans r29at1
    have r30at2 : t2.regs.get? .x30 = some 60000000 :=
      updateHit p t1 88 4 .x30 60000000 (by decide)
    obtain ⟨seg3,at3⟩ := take92 e at2 diff r29at2 60000000 r30at2 test
    let t3 := branch p t2 92 4 98 true
    have r9at3 : t3.regs.get? .x9 = some p.arg :=
      (branchOther p t2 92 4 98 true .x9 (by decide) (by decide)).trans r9at2
    have r7at3 : t3.regs.get? .x7 = some 1000000 :=
      (branchOther p t2 92 4 98 true .x7 (by decide) (by decide)).trans r7at2
    have r28at3 : t3.regs.get? .x28 = some 1000 :=
      (branchOther p t2 92 4 98 true .x28 (by decide) (by decide)).trans r28at2
    have r29at3 : t3.regs.get? .x29 = some diff :=
      (branchOther p t2 92 4 98 true .x29 (by decide) (by decide)).trans r29at2
    refine ⟨t3,(seg1.append (seg2.append (seg3))),at3,r9at3,r7at3,r28at3,?_⟩
    rw [r29at3,delay,Nat.min_eq_right (by omega)] <;> rfl
  · rw [if_neg lt]
    have test : zopz0zI_u diff 60000000 = false := by
      simp [zopz0zI_u,Sail.BitVec.toNatInt,val];omega
    obtain ⟨seg1,at1⟩ := step84 e h
    let t1 := update p u 84 4 .x30 59998208
    have r9at1 : t1.regs.get? .x9 = some p.arg :=
      (updateOther p u 84 4 .x30 .x9 59998208 (by decide) (by decide) (by decide)).trans arg
    have r7at1 : t1.regs.get? .x7 = some 1000000 :=
      (updateOther p u 84 4 .x30 .x7 59998208 (by decide) (by decide) (by decide)).trans divisor
    have r28at1 : t1.regs.get? .x28 = some 1000 :=
      (updateOther p u 84 4 .x30 .x28 59998208 (by decide) (by decide) (by decide)).trans scale
    have r29at1 : t1.regs.get? .x29 = some diff :=
      (updateOther p u 84 4 .x30 .x29 59998208 (by decide) (by decide) (by decide)).trans v
    have r30at1 : t1.regs.get? .x30 = some 59998208 :=
      updateHit p u 84 4 .x30 59998208 (by decide)
    obtain ⟨seg2,at2⟩ := step88 e at1 59998208 r30at1
    let t2 := update p t1 88 4 .x30 60000000
    have r9at2 : t2.regs.get? .x9 = some p.arg :=
      (updateOther p t1 88 4 .x30 .x9 60000000 (by decide) (by decide) (by decide)).trans r9at1
    have r7at2 : t2.regs.get? .x7 = some 1000000 :=
      (updateOther p t1 88 4 .x30 .x7 60000000 (by decide) (by decide) (by decide)).trans r7at1
    have r28at2 : t2.regs.get? .x28 = some 1000 :=
      (updateOther p t1 88 4 .x30 .x28 60000000 (by decide) (by decide) (by decide)).trans r28at1
    have r29at2 : t2.regs.get? .x29 = some diff :=
      (updateOther p t1 88 4 .x30 .x29 60000000 (by decide) (by decide) (by decide)).trans r29at1
    have r30at2 : t2.regs.get? .x30 = some 60000000 :=
      updateHit p t1 88 4 .x30 60000000 (by decide)
    obtain ⟨seg3,at3⟩ := skip92 e at2 diff r29at2 60000000 r30at2 test
    let t3 := branch p t2 92 4 96 false
    have r9at3 : t3.regs.get? .x9 = some p.arg :=
      (branchOther p t2 92 4 96 false .x9 (by decide) (by decide)).trans r9at2
    have r7at3 : t3.regs.get? .x7 = some 1000000 :=
      (branchOther p t2 92 4 96 false .x7 (by decide) (by decide)).trans r7at2
    have r28at3 : t3.regs.get? .x28 = some 1000 :=
      (branchOther p t2 92 4 96 false .x28 (by decide) (by decide)).trans r28at2
    have r29at3 : t3.regs.get? .x29 = some diff :=
      (branchOther p t2 92 4 96 false .x29 (by decide) (by decide)).trans r29at2
    have r30at3 : t3.regs.get? .x30 = some 60000000 :=
      (branchOther p t2 92 4 96 false .x30 (by decide) (by decide)).trans r30at2
    obtain ⟨seg4,at4⟩ := step96 e at3 60000000 r30at3
    let t4 := update p t3 96 2 .x29 60000000
    have r9at4 : t4.regs.get? .x9 = some p.arg :=
      (updateOther p t3 96 2 .x29 .x9 60000000 (by decide) (by decide) (by decide)).trans r9at3
    have r7at4 : t4.regs.get? .x7 = some 1000000 :=
      (updateOther p t3 96 2 .x29 .x7 60000000 (by decide) (by decide) (by decide)).trans r7at3
    have r28at4 : t4.regs.get? .x28 = some 1000 :=
      (updateOther p t3 96 2 .x29 .x28 60000000 (by decide) (by decide) (by decide)).trans r28at3
    have r29at4 : t4.regs.get? .x29 = some 60000000 :=
      updateHit p t3 96 2 .x29 60000000 (by decide)
    refine ⟨t4,(seg1.append (seg2.append (seg3.append (seg4)))),at4,r9at4,r7at4,r28at4,?_⟩
    rw [r29at4,delay,Nat.min_eq_left (by omega)] <;> rfl

end Quic.ShellTime.RISCV64.WaitProof
