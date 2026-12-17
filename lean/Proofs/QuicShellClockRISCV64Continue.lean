import Proofs.QuicShellClockRISCV64Ask
import Proofs.QuicShellClockFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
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



open Quic.ShellClock (Bytes)

theorem failedCheck (e : Loaded c l p s) (h : At c p s u 13 140) (x : Word)
    (value : u.regs.get? .x10 = some x) (bad : x = 0 ∨ 2^64 - 4095 ≤ x.toNat) :
    ∃ z, Segment (engine c p) p.ret u (Clock.checkPlan p .linuxRV) z ∧ At c p s z 13 152 := by
  exact ⟨_,take140 e h x value (noProgress x bad)⟩

theorem nextCheck (e : Loaded c l p s) (h : At c p s u 13 140)
    (arg : u.regs.get? .x9 = some p.arg) (i k : Nat)
    (idx : u.regs.get? .x18 = some (BitVec.ofNat 64 i))
    (value : u.regs.get? .x10 = some (BitVec.ofNat 64 k))
    (positive : 0 < k) (small : k ≤ 32) :
    ∃ z, Segment (engine c p) p.ret u (Clock.checkPlan p .linuxRV ++ Clock.nextReadPlan p .linuxRV) z ∧
      At c p s z 13 108 ∧ z.regs.get? .x9 = some p.arg ∧
      z.regs.get? .x18 = some (BitVec.ofNat 64 (i+k)) ∧ z.mem = u.mem := by
  let x := BitVec.ofNat 64 i
  let y := BitVec.ofNat 64 k
  have good : 0 < y.toNat ∧ y.toNat ≤ 32 := by
    rw [show y.toNat = k from Nat.mod_eq_of_lt (by omega)]
    exact ⟨positive,small⟩
  obtain ⟨j,a⟩ := skip140 e h y value (progress y good)
  let v := branch p u 140 4 144 false
  obtain ⟨add,b⟩ := step144 e a x
    ((branchOther p u 140 4 144 false .x18 (by decide) (by decide)).trans idx) y
    ((branchOther p u 140 4 144 false .x10 (by decide) (by decide)).trans value)
  let w := update p v 144 2 .x18 (x+y)
  obtain ⟨back,d⟩ := take146 e b
  refine ⟨_,j.append (add.append back),d,?_,?_,rfl⟩
  · exact (branchOther p w 146 2 108 true .x9 (by decide) (by decide)).trans
      ((updateOther p v 144 2 .x18 .x9 (x+y) (by decide) (by decide) (by decide)).trans
      ((branchOther p u 140 4 144 false .x9 (by decide) (by decide)).trans arg))
  · rw [BitVec.ofNat_add]
    exact (branchOther p w 146 2 108 true .x18 (by decide) (by decide)).trans
      (updateHit p v 144 2 .x18 (x+y) (by decide))

end Quic.ShellTime.RISCV64.ClockProof
