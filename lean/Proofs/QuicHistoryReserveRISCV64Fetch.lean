import Expected.QuicHistoryReserveContract
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.HistoryReserve.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail Quic.RISCV64.LinuxRAM

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

inductive Site
  | alloc | free
  deriving DecidableEq, Repr

def call : Site → Linked.NestedCall
  | .alloc => (Linked.nested .linuxRV)[0]'(by decide)
  | .free => (Linked.nested .linuxRV)[1]'(by decide)

def halfword (offset : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (Linked.rvBytes[offset]!.toNat + 256 * Linked.rvBytes[offset+1]!.toNat)

def word (site : Site) : BitVec 32 :=
  halfword ((call site).offset + 2) ++ halfword (call site).offset

def immediate : Site → BitVec 21
  | .alloc => -64206
  | .free => -64068

def sitePC (site : Site) : Address :=
  Linked.entry .linuxRV + BitVec.ofNat 64 (call site).offset

private theorem decodeRegister (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem linked_destination (site : Site) :
    sitePC site + (immediate site).signExtend 64 = (call site).destination := by
  cases site <;> decide +kernel

theorem linked_decode (site : Site) (s : RAMMachine)
    (noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (word site)).run s =
      .ok (.JAL (immediate site, .Regidx 1)) s := by
  have allocWord : word .alloc = 0xd32f00ef#32 := by
    decide +kernel
  have freeWord : word .free = 0xdbcf00ef#32 := by
    decide +kernel
  cases site
  · rw [allocWord]
    unfold encdec_backwards immediate
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      pauseEnabled, noLanding, ↓reduceIte]
    rfl
  · rw [freeWord]
    unfold encdec_backwards immediate
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister,
      pauseEnabled, noLanding, ↓reduceIte]
    rfl

theorem fetch_linked_call {mapping : LinuxMapping} {s : RAMMachine} (site : Site)
    (atPC : s.regs.get? .PC = some (sitePC site))
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (grant : FetchGranules mapping s (sitePC site)
      (halfword (call site).offset) (halfword ((call site).offset + 2))) :
    (fetch ()).run s =
      .ok (.F_Base (halfword ((call site).offset + 2) ++ halfword (call site).offset)) s := by
  have aligned : Sail.BitVec.access (sitePC site) 0 = 0#1 := by cases site <;> decide +kernel
  have ordinary : isRVC (halfword (call site).offset) = false := by cases site <;> decide +kernel
  simpa only [ordinary, Bool.false_eq_true, if_false] using
    fetch_from_mapping _ _ _ atPC aligned compressed grant

private def cutoffPC : Address := Linked.entry .linuxRV + 172
private def keepPC : Address := Linked.entry .linuxRV + 182
private def cutoffWord : BitVec 32 := halfword 174 ++ halfword 172
private def cutoffBranch : instruction := .BTYPE (10, .Regidx 30, .Regidx 5, .BGEU)

private def executeCutoff : instruction → SailM ExecutionResult
  | .BTYPE (imm, rhs, lhs, .BGEU) => execute_BTYPE imm rhs lhs .BGEU
  | _ => pure (.Illegal_Instruction ())

/-- The branch uses the pinned ordinary-RAM handler, whose generated body is
checked against the Sail source in Models.RISCV64Platform. -/
theorem cutoff_dispatch_agrees :
    executeCutoff cutoffBranch = Quic.RVPlatform.execute_BTYPE 10 (.Regidx 30) (.Regidx 5) .BGEU := rfl

private theorem cutoff_decode (s : RAMMachine)
    (noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards cutoffWord).run s = .ok cutoffBranch s := by
  have encoding : cutoffWord = 0x01e2f563#32 := by decide +kernel
  rw [encoding]
  unfold encdec_backwards cutoffBranch
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure,
    decodeRegister, pauseEnabled, noLanding, ↓reduceIte]
  rfl

/-- Execute the exact linked unsigned cutoff branch. On equality, retain the
current history entry and proceed to the reservation size decision. -/
theorem fetched_cutoff {mapping : LinuxMapping} (s : RAMMachine) (time cutoff : Address)
    (atPC : s.regs.get? .PC = some cutoffPC)
    (grant : FetchGranules mapping s cutoffPC (halfword 172) (halfword 174))
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (left : (rX_bits (.Regidx 5)).run (put s .nextPC (cutoffPC + 4)) =
      .ok time (put s .nextPC (cutoffPC + 4)))
    (right : (rX_bits (.Regidx 30)).run (put s .nextPC (cutoffPC + 4)) =
      .ok cutoff (put s .nextPC (cutoffPC + 4)))
    (jumpEnabled : (currentlyEnabled .Ext_Zca).run (put s .nextPC (cutoffPC + 4)) =
      .ok true (put s .nextPC (cutoffPC + 4))) :
    let staged := put s .nextPC (cutoffPC + 4)
    (retireFetched executeCutoff).run s =
      .ok true (if cutoff.toNat ≤ time.toNat
        then put (put staged .nextPC keepPC) .PC keepPC
        else put staged .PC (cutoffPC + 4)) := by
  dsimp only
  let staged := put s .nextPC (cutoffPC + 4)
  have fetched : (fetch ()).run s = .ok (.F_Base cutoffWord) s := by
    have even : Sail.BitVec.access cutoffPC 0 = 0#1 := by decide +kernel
    have ordinary : isRVC (halfword 172) = false := by decide +kernel
    simpa only [ordinary, Bool.false_eq_true, if_false] using
      fetch_from_mapping _ _ _ atPC even compressed grant
  have stagePC : staged.regs.get? .PC = some cutoffPC :=
    (read_put_other _ _ _ _ (by decide : Register.PC ≠ .nextPC)).trans atPC
  have target : cutoffPC + sign_extend (m := 64) (10#13) = keepPC := by decide +kernel
  have aligned : Sail.BitVec.access keepPC 0 = 0#1 := by decide +kernel
  have jump := permit_jump staged keepPC aligned jumpEnabled
  have readTime : (rX_bits (.Regidx 5)).run staged = .ok time staged := left
  have readCutoff : (rX_bits (.Regidx 30)).run staged = .ok cutoff staged := right
  have effect : (executeCutoff cutoffBranch).run staged =
      .ok (.Retire_Success ())
        (if cutoff.toNat ≤ time.toNat then put staged .nextPC keepPC else staged) := by
    rw [cutoff_dispatch_agrees]
    simp only [execute_BTYPE, run_bind, readTime, readCutoff, run_pure]
    by_cases h : cutoff.toNat ≤ time.toNat <;>
      simp [zopz0zKzJ_u, Sail.BitVec.toNatInt, h,
        run_read staged .PC _ stagePC, target, jump, RETIRE_SUCCESS]
  by_cases h : cutoff.toNat ≤ time.toNat
  · rw [if_pos h] at effect ⊢
    exact retire_base executeCutoff cutoffWord cutoffBranch cutoffPC keepPC atPC fetched
      (cutoff_decode s noLanding) effect (read_put _ _ _)
  · rw [if_neg h] at effect ⊢
    exact retire_base executeCutoff cutoffWord cutoffBranch cutoffPC (cutoffPC + 4) atPC fetched
      (cutoff_decode s noLanding) effect (read_put _ _ _)

end Quic.HistoryReserve.RISCV64
