import Expected.QuicSetLossTimerRISCV64Caller
import Proofs.QuicCloseTimerRISCV64Prefix
import Proofs.QuicSetLossTimerRelinked

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.SetLossTimer.Linked (Site callOffset)
open Quic.CloseTimer.RISCV64 (decodeRegister add_immediate jump_link pauseEnabled)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def immediate (site : Site) : BitVec 21 :=
  ((callOffset .linuxRV site.call).getD 0).setWidth 21

private theorem signImmediate (site : Site) (member : site ∈ Relinked.incoming .linuxRV) :
    callOffset .linuxRV site.call = some ((immediate site).signExtend 64) := by
  simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem callDecode (s : RAMMachine) (site : Site) (member : site ∈ Relinked.incoming .linuxRV)
    (legal : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (callerHalfword site.call 2 ++ callerHalfword site.call 0)).run s =
      .ok (.JAL (immediate site, .Regidx 1)) s := by
  simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    unfold encdec_backwards <;>
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled, legal, ↓reduceIte] <;> rfl

theorem caller_equal : CallerExpected := by
  intro mapping s slide conn node stack site incoming pc target link entry
  let a := callerMove s pc conn
  let b := callerAddress s pc conn node
  let am := put s .nextPC (pc - 4)
  let bm := put a .nextPC pc
  let cm := put b .nextPC (pc + 4)
  let after := put (put cm .nextPC target) .x1 link
  let t := put after .PC target
  have aPC : a.regs.get? .PC = some (pc - 4) := read_put _ _ _
  have bPC : b.regs.get? .PC = some pc := read_put _ _ _
  have left (pc : Word) : pc - 6 + 2#64 = pc - 4 := by bv_omega
  have right (pc : Word) : pc - 4 + 4#64 = pc := by bv_omega
  have moveRead : (rX_bits (.Regidx 9)).run am = .ok conn am := by
    have atRegister := (read_put_other s .nextPC .x9 (pc - 4) (by decide)).trans entry.connected
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read am .x9 conn atRegister
  have nodeRead : (rX_bits (.Regidx 25)).run bm = .ok node bm := by
    have atRegister : bm.regs.get? .x25 = some node := by
      simpa (disch := decide) only [bm, a, callerMove, read_put_other] using entry.clockBase
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read bm .x25 node atRegister
  have moveEffect : (execute (.C_MV (.Regidx 10, .Regidx 9))).run am =
      .ok (.Retire_Success ()) (put am .x10 conn) := by
    have zero : (rX_bits (.Regidx 0)).run am = .ok 0 am := rfl
    change (execute_RTYPE (.Regidx 9) (.Regidx 0) (.Regidx 10) .ADD).run am = _
    simp only [execute_RTYPE, run_bind, moveRead, zero]
    change EStateM.Result.ok (ExecutionResult.Retire_Success ()) (put am .x10 (0#64 + conn)) = _
    rw [BitVec.zero_add]
  have addressEffect : (execute (.ITYPE (208, .Regidx 25, .Regidx 11, .ADDI))).run bm =
      .ok (.Retire_Success ()) (put bm .x11 (node + 208)) := by
    change (execute_ITYPE 208 (.Regidx 25) (.Regidx 11) .ADDI).run bm = _
    exact add_immediate 208 _ _ node nodeRead rfl
  have placement := Quic.SetLossTimer.Relinked.placements .linuxRV slide site (List.mem_append_left _ incoming)
  have nested : site.target = none := by
    simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at incoming
    rcases incoming with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have lands : pc + (immediate site).signExtend 64 = target := by
    simpa [pc, target, Relinked.destination, nested, signImmediate site incoming] using placement.1
  have jumpEffect : (execute (.JAL (immediate site, .Regidx 1))).run cm =
      .ok (.Retire_Success ()) after := by
    change (execute_JAL (immediate site) (.Regidx 1)).run cm = _
    have pcStage : cm.regs.get? .PC = some pc :=
      (read_put_other b .nextPC .PC _ (by decide)).trans bPC
    have nextStage : cm.regs.get? .nextPC = some link := read_put _ _ _
    have ran := jump_link (immediate site) pc link pcStage nextStage
      (by rw [lands]; exact entry.aligned 3) entry.stageEnabled
    rwa [lands] at ran
  have f0 := fetch_from_mapping (pc - 6) 0x8526 0x8593 entry.initial (entry.aligned 0) entry.moveEnabled
    (initialFetchGranules_to_fetchGranules entry.moveCode)
  rw [if_pos (show isRVC 0x8526 = true by decide)] at f0
  have f1 := fetch_from_mapping (pc - 4) 0x8593 0x0d0c aPC (entry.aligned 1) entry.addrEnabled
    (initialFetchGranules_to_fetchGranules entry.addrCode)
  rw [if_neg (show isRVC 0x8593 ≠ true by decide)] at f1
  have f2 := fetch_from_mapping pc (callerHalfword site.call 0) (callerHalfword site.call 2)
    bPC (entry.aligned 2) entry.callEnabled (initialFetchGranules_to_fetchGranules entry.callCode)
  have wide : isRVC (callerHalfword site.call 0) ≠ true := by
    simp only [Relinked.incoming, List.mem_cons, List.not_mem_nil, or_false] at incoming
    rcases incoming with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [if_neg wide] at f2
  have d0 : (encdec_compressed_backwards 0x8526).run s = .ok (.C_MV (.Regidx 10, .Regidx 9)) s := by
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, entry.moveEnabled, ↓reduceIte]
    rfl
  have d1 : (encdec_backwards 0x0d0c8593).run a = .ok (.ITYPE (208, .Regidx 25, .Regidx 11, .ADDI)) a := by
    have legal : (currentlyEnabled .Ext_Zicfilp).run a = .ok false a := entry.legalAddress
    unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled, legal, ↓reduceIte]
    rfl
  have run0 := retire_compressed (after := put am .x10 conn) execute _ _ (pc - 6) (pc - 4)
    entry.initial f0 d0
  rw [left] at run0
  have run1 := retire_base (after := put bm .x11 (node + 208)) execute _ _ (pc - 4) pc aPC f1 d1
  rw [right] at run1
  have run2 := retire_base (after := after) execute _ _ pc target bPC f2
    (callDecode b site incoming entry.legalCall) jumpEffect
    ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x1)).trans (read_put _ _ _))
  refine ⟨t, .next entry.initial (run0 moveEffect ?_) (.next aPC (run1 addressEffect ?_) (.next bPC run2 .done)),
    read_put _ _ _, ?_, rfl, ?_, ?_, ?_⟩
  · exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _)
  · exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _)
  · simp (disch := decide) only [t, after, read_put_other, read_put]
  · simp (disch := decide) only [t, after, cm, b, callerAddress, callerMove, read_put_other, read_put]
  · simp (disch := decide) only [t, after, cm, b, callerAddress, callerMove, read_put_other, read_put]
  · simpa (disch := decide) only [t, after, cm, b, callerAddress, callerMove, read_put_other] using entry.stackPointer

end Quic.SetLossTimer.RISCV64
