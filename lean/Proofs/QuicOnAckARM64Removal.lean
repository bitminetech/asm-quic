import Expected.QuicOnAckARM64Removal
import Proofs.QuicOnAckARM64SearchBridge
import Std.Tactic.BVDecide

namespace Quic.OnAck.ARM64.Portable

open Arm64
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem one {base : Word} {s t : Arm64.State} {site : Nat} {i : Instr}
    (ready : s.status = .Running) (pc : s.pc = addr base site)
    (image : code base s.mem site) (decoded : decode (word site) = some i)
    (effect : (program base).evalInst i s = t) :
    Fetched (program base) s [observe s i] t := by
  obtain ⟨aligned, enabled, word⟩ := image
  refine .next ready ?_ effect (.done _)
  rw [pc]
  simp only [Program.fetchMem, aligned, enabled, word, decoded, Bool.not_true]
  rfl

private theorem appendFetched {p : Program} {s t u : Arm64.State}
    {left right : List Event} (l : Fetched p s left t) (r : Fetched p t right u) :
    Fetched p s (left ++ right) u := by
  induction l with
  | done => exact r
  | next ready fetch step _ ih => exact .next ready fetch step (ih r)

private theorem nextPC {base : Word} {s : Arm64.State} {site : Nat}
    (pc : s.pc = addr base site) :
    s.advancePC = s.setPC (addr base (site + 4)) := by
  simp [Arm64.State.advancePC, Arm64.State.setPC, addr, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem readPC (s : Arm64.State) (pc : Word) (r : BitVec 5) :
    reg (s.setPC pc) r = reg s r := rfl


private theorem decodedRanges (before after : Arm64.State) (retired : retirementReturn before after) :
    removalAck after = removalAck before := by
  obtain ⟨_, _, regs, rangeWords, _⟩ := retired
  have space := regs 20#5 (by decide) (by decide)
  have ranges := regs 21#5 (by decide) (by decide)
  have count := regs 22#5 (by decide) (by decide)
  have delay := regs 23#5 (by decide) (by decide)
  unfold removalAck removalRanges
  rw [space, ranges, count, delay]
  congr 1
  apply List.map_congr_left
  intro i hi
  have lo := rangeWords i (List.mem_range.mp hi) ⟨0, by decide⟩
  have upper := rangeWords i (List.mem_range.mp hi) ⟨1, by decide⟩
  let a := rangeAddress (reg before 21#5) i
  change after.mem.read64 (a + 0#64) = before.mem.read64 (a + 0#64) at lo
  rw [BitVec.add_zero] at lo
  change after.mem.read64 (a + 8#64) = before.mem.read64 (a + 8#64) at upper
  dsimp only
  rw [lo, upper]

theorem matching_record_is_eligible (s : Arm64.State) (hit : recordMatches s = true)
    (spaceBound : (recordSpace (removalInfo s)).toNat < 3)
    (spacePointer : reg s 26#5 =
      reg s 19#5 + BitVec.ofNat 64 (344 + 496 * (recordSpace (removalInfo s)).toNat)) :
    eligibleRetirement s := by
  rw [recordMatches_matches_ack s (reg s 23#5), Bool.and_eq_true] at hit
  have live : removalInfo s &&& 0x01000000#64 ≠ 0#64 := by
    simpa [bne, removalInfo, recordInfo] using hit.1
  exact ⟨live, spaceBound, hit.2, spacePointer⟩

theorem fetched_removal_call : RemovalExpected := by
  intro base target s Granted readOnly ready pc moveCode callCode linked eligible granted callee
  let a := (s.writeReg64 (.gpr 1#5) 1#64).setPC (addr base 0x1d0)
  let entry := retirementEntry base target s
  have move := one ready pc moveCode (i := .moveWide .W64 .MOVZ (.gpr 1#5) 1 0)
    (by decide +kernel) (t := a) (by
      change (s.writeReg64 (.gpr 1#5) 1#64).advancePC = _
      rw [nextPC (site := 0x1cc) (pc := show (s.writeReg64 (.gpr 1#5) 1#64).pc = _ from pc)])
  have call := one (show a.status = .Running from ready) (show a.pc = addr base 0x1d0 from rfl)
    callCode (i := .bl (-1616#64)) (by decide +kernel) (t := entry) (by
      change (a.writeReg64 .lr (a.pc + 4#64)).setPC (a.pc + -1616#64) = _
      have next : a.pc + 4#64 = addr base 0x1d4 := by simp [a, Arm64.State.setPC, addr, BitVec.add_assoc]
      rw [next, ← BitVec.sub_eq_add_neg, show a.pc = addr base 0x1d0 from rfl, linked]
      rfl)
  obtain ⟨back, inner, ran, ret, effects, accounted, unchanged, branchCode⟩ :=
    callee entry ready rfl rfl rfl eligible granted
  let t := back.setPC (addr base 0x11c)
  have bounce := one effects.1 ret branchCode (i := .b (-184#64)) (by decide +kernel) (t := t) (by
    change back.setPC (back.pc + -184#64) = _
    rw [ret]
    have dest : addr base 0x1d4 + -184#64 = addr base 0x11c := by
      unfold addr
      bv_omega
    rw [dest])
  have preserved (r : BitVec 5) (lo : 19 ≤ r.toNat) (hi : r.toNat ≤ 29) : reg entry r = reg s r := by
    have normal : r ≠ 31#5 := by intro h; subst r; exact (by decide : ¬ (31#5).toNat ≤ 29) hi
    have not1 : r ≠ 1#5 := by intro h; subst r; exact (by decide : ¬ 19 ≤ (1#5).toNat) lo
    have not30 : r ≠ 30#5 := by intro h; subst r; exact (by decide : ¬ (30#5).toNat ≤ 29) hi
    simp [entry, retirementEntry, reg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      RegFile.read, RegFile.write, normal, not1, not30]
  have r0 : reg entry 0#5 = reg s 0#5 := rfl
  have originalInfo : removalInfo entry = removalInfo s := rfl
  have effect : retirementReturn s t := by
    obtain ⟨live, stack, regs, rest⟩ := effects
    refine ⟨live, stack, fun r lo hi => (regs r lo hi).trans (preserved r lo hi), ?_⟩
    rw [preserved 22#5 (by decide) (by decide), preserved 21#5 (by decide) (by decide),
      preserved 19#5 (by decide) (by decide), r0, originalInfo] at rest
    exact rest
  refine ⟨t, _, appendFetched move (appendFetched call (appendFetched ran bounce)), rfl, effect,
    ?_, decodedRanges s t effect, unchanged⟩
  unfold retirementAccounting retireBytes retireElicit at *
  rw [preserved 19#5 (by decide) (by decide), preserved 26#5 (by decide) (by decide), originalInfo] at accounted
  exact accounted

theorem retired_range_coverage (before after : Arm64.State) (retired : retirementReturn before after)
    (space pn : Nat) : (removalAck after).covers space pn = (removalAck before).covers space pn := by
  rw [decodedRanges before after retired]

theorem retired_keeps_batch_mark (before after : Arm64.State) (retired : retirementReturn before after) :
    (after.mem.read64 (reg before 0#5 + 16#64)).getLsbD 27 =
      (removalInfo before).getLsbD 27 := by
  obtain ⟨_, _, _, _, _, _, _, info⟩ := retired
  rw [info, BitVec.getLsbD_and]
  simp only [show (~~~(0x01000000#64)).getLsbD 27 = true by decide, Bool.and_true]

end Quic.OnAck.ARM64.Portable
