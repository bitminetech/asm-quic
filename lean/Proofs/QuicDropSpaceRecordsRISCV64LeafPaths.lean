import Proofs.QuicRecordAtRISCV64Equal
import Proofs.QuicSpaceRV
import Proofs.QuicDropSpaceRecordsRISCV64Config

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

theorem advanceAt {p : Address} (pc : m.regs.get? .PC = some p) :
    advance g m =
      match (retireFetched (handler g p)).run m with
      | .ok true u => some u
      | _ => none := by
  unfold advance
  rw [pc]
  rfl

theorem childStep {pc : Address} {exec : instruction → SailM ExecutionResult}
    (active : pc ≠ g.resume) (which : handler g pc = exec)
    (atPC : m.regs.get? .PC = some pc) (step : (retireFetched exec).run m = .ok true t) :
    Until g m t := by
  refine .next (fun stop => active (Option.some.inj (atPC.symm.trans stop))) ?_ (.done _)
  rw [advanceAt atPC,which,step]

theorem recordPC (h : Grants g) {pc : Address} (small : (pc-(g.base-672)).toNat < 42) :
    pc ≠ g.resume ∧ handler g pc = Quic.RecordAt.RISCV64.executeSite := by
  refine ⟨fun eq => by rw [eq] at small;exact Nat.not_lt.mpr h.away.2.1 small,?_⟩
  have apart : 246 ≤ (pc-g.base).toNat := by bv_omega
  simp only [handler,if_neg (show ¬(pc-g.base).toNat < 28 by omega),
    if_neg (show ¬(pc-g.base).toNat < 216 by omega),if_neg (Nat.not_lt.mpr apart),
    if_pos small]

open Quic.RecordAt.RISCV64 in
theorem recordPath (h : Grants g) (c : Quic.RecordAt.RISCV64.Context)
    (entry : c.p.pc = g.base-672) :
    Until g c.p.entry (call15 c.p) := by
  have step {s u : RAMMachine} (i : Nat) (hi : i < 42) (whereAt : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 i))
      (run : (retireFetched Quic.RecordAt.RISCV64.executeSite).run s = .ok true u) : Until g s u := by
    have e := recordPC h (pc := c.p.pc + BitVec.ofNat 64 i) (by
      rw [← entry,BitVec.add_comm c.p.pc,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact hi)
    exact childStep e.1 e.2 whereAt run
  have p0 := step 0 (by decide) (by simp [c.pc]) (step1 c)
  have p1 := step 4 (by decide) (by exact read_put _ _ _) (step2 c)
  have p2 := step 8 (by decide) (by exact read_put _ _ _) (step3 c)
  have p3 := step 10 (by decide) (by exact read_put _ _ _) (step4 c)
  have p4 := step 12 (by decide) (by exact read_put _ _ _) (step5 c)
  have p5 := step 16 (by decide) (by exact read_put _ _ _) (step6 c)
  have p6 := step 20 (by decide) (by exact read_put _ _ _) (step7 c)
  have p7 := step 22 (by decide) (by exact read_put _ _ _) (step8 c)
  have p8 := step 26 (by decide) (by exact read_put _ _ _) (step9 c)
  have p9 := step 28 (by decide) (by exact read_put _ _ _) (step10 c)
  have p10 := step 30 (by decide) (by exact read_put _ _ _) (step11 c)
  have p11 := step 34 (by decide) (by exact read_put _ _ _) (step12 c)
  have p12 := step 36 (by decide) (by exact read_put _ _ _) (step13 c)
  have p13 := step 38 (by decide) (by exact read_put _ _ _) (step14 c)
  have p14 := step 40 (by decide) (by exact read_put _ _ _) (step15 c)
  exact p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14))))))))))))))

theorem spacePC (h : Grants g) {pc : Address} (small : (pc-(g.base-2544)).toNat < 20) :
    pc ≠ g.resume ∧ handler g pc = Quic.Space.RISCV64.executeSite := by
  refine ⟨fun eq => by rw [eq] at small;exact Nat.not_lt.mpr h.away.2.2.1 small,?_⟩
  have apart : 246 ≤ (pc-g.base).toNat := by bv_omega
  have other : 42 ≤ (pc-(g.base-672)).toNat := by bv_omega
  simp only [handler,if_neg (show ¬(pc-g.base).toNat < 28 by omega),
    if_neg (show ¬(pc-g.base).toNat < 216 by omega),if_neg (Nat.not_lt.mpr apart),
    if_neg (Nat.not_lt.mpr other),if_pos small]

open Quic.Space.RISCV64 in
theorem spacePath (h : Grants g) (c : Quic.Space.RISCV64.Context)
    (entry : c.p.pc = g.base-2544) (valid : Quic.Space.Registered.validIndex c.p.index) :
    Until g c.p.entry (call7 c.p) := by
  have step {s u : RAMMachine} (i : Nat) (hi : i < 20) (whereAt : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 i))
      (run : (retireFetched Quic.Space.RISCV64.executeSite).run s = .ok true u) : Until g s u := by
    have e := spacePC h (pc := c.p.pc + BitVec.ofNat 64 i) (by
      rw [← entry,BitVec.add_comm c.p.pc,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      exact hi)
    exact childStep e.1 e.2 whereAt run
  have p0 := step 0 (by decide) (by simp [c.pc]) (step1 c)
  have p1 := step 2 (by decide) (by exact read_put _ _ _) (step2 c)
  have p2 := step 6 (by decide) (by exact read_put _ _ _) (step3 c valid)
  have p3 := step 10 (by decide) (by exact read_put _ _ _) (step4 c)
  have p4 := step 14 (by decide) (by exact read_put _ _ _) (step5 c)
  have p5 := step 16 (by decide) (by exact read_put _ _ _) (step6 c)
  have p6 := step 18 (by decide) (by exact read_put _ _ _) (step7 c)
  exact p0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6))))))


end Quic.DropSpaceRecords.RISCV64
