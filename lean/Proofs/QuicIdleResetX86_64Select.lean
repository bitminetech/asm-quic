import Expected.QuicIdleResetX86_64Select
import Proofs.QuicIdleResetX86_64Steps

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

set_option maxRecDepth 5000
set_option maxHeartbeats 4500000

private theorem immediateMove (s : Cpu) (r : GPR) (v : Word) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg r) (.imm v), n⟩ s = move s r v (s.rip + BitVec.ofNat 64 n) := by
  simp [move, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc_q,
    Value.writeView]

private theorem unconditional (s : Cpu) (disp : Word) (live : s.ms = none)
    (target : canonical (s.rip + 2#64 + disp) = true) :
    step ⟨.jmp (.rel disp), 2⟩ s = {s with rip := s.rip + 2#64 + disp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, target]

private def projection (s : Cpu) :=
  (s.mem, s.ms, s.regs.rsp, s.regs.rdi, s.regs.rsi, s.regs.rdx, nonvolatile s, ambient s)

private theorem convert (base : Word) (s : Cpu) (ip : s.rip = address base 32)
    (live : s.ms = none) (image : memoryImage base s.mem = byteImage)
    (exec : ∀ off, off < byteImage.length → canonical (address base off) = true) :
    ∃ t, Fetched base s (convertTrace base s.regs.rax) t ∧ t.rip = address base 63 ∧
      t.regs.rax = saturatedMicros s.regs.rax ∧ t.regs.rcx = s.regs.rcx ∧ projection t = projection s := by
  let limit : Word := 0x4189374bc6a7ef
  let q42 := move s .r8 limit (address base 42)
  let q45 := compare q42 s.regs.rax limit (address base 45)
  have load : Fetched base s [plain base 32] q42 := by
    refine fetched base 32 s q42 ⟨.mov .q (.reg .r8) (.imm limit), 10⟩ _
      image live ip rfl (by decide) ?_ ?_
    · change (s.rip, none, none) = _
      rw [ip]; rfl
    · rw [immediateMove s .r8 limit 10 live, ip, sumAddr]
  have compareLimit : Fetched base q42 [plain base 42] q45 := by
    refine fetched base 42 q42 q45 ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ _
      image live rfl rfl (by decide) rfl ?_
    refine (cmpReg q42 .rax .r8 live).trans ?_
    change compare q42 s.regs.rax limit (address base 42 + BitVec.ofNat 64 3) = _
    rw [sumAddr]
  have limitValue : limit.toNat = maxMilliseconds := by decide
  have test : Cc.eval .a q45.flags = decide (maxMilliseconds < s.regs.rax.toNat) := by
    change Cc.eval .a (Flags.sub .q s.regs.rax limit q42.flags) = _
    rw [above, limitValue]
  by_cases hi : maxMilliseconds < s.regs.rax.toNat
  · let q56 := {q45 with rip := address base 56}
    let t := move q56 .rax disabled (address base 63)
    have target : q45.rip + 2#64 + (↑(9 : Int) : Word) = address base 56 := by
      change address base 45 + BitVec.ofNat 64 2 + BitVec.ofNat 64 9 = _
      rw [sumAddr, sumAddr]
    have jump : Fetched base q45 [plain base 45] q56 := by
      refine fetched base 45 q45 q56 ⟨.jcc .a 9, 2⟩ _ image live rfl rfl (by decide) rfl ?_
      refine (jumpTake q45 .a 9 live (test.trans (decide_eq_true hi)) (target.symm ▸ exec 56 (by decide))).trans ?_
      rw [target]
    have set : Fetched base q56 [plain base 56] t := by
      refine fetched base 56 q56 t ⟨.mov .q (.reg .rax) (.imm disabled), 7⟩ _
        image live rfl rfl (by decide) rfl ?_
      refine (immediateMove q56 .rax disabled 7 live).trans ?_
      change move q56 .rax disabled (address base 56 + BitVec.ofNat 64 7) = _
      rw [sumAddr]
    refine ⟨t, ?_, rfl, ?_, rfl, rfl⟩
    · simpa only [convertTrace, if_pos hi] using append load (append compareLimit (append jump set))
    · rw [saturatedMicros, if_pos hi]; rfl
  · let q47 := {q45 with rip := address base 47}
    let q54 := scaled 1000 q47
    let t := {q54 with rip := address base 63}
    have skip : Fetched base q45 [plain base 45] q47 := by
      refine fetched base 45 q45 q47 ⟨.jcc .a 9, 2⟩ _ image live rfl rfl (by decide) rfl ?_
      refine (jumpSkip q45 .a 9 live (test.trans (decide_eq_false hi))).trans ?_
      change {q45 with rip := address base 45 + BitVec.ofNat 64 2} = _
      rw [sumAddr]
    have mul : Fetched base q47 [plain base 47] q54 :=
      fetched base 47 q47 q54 (scale 1000) _ image live rfl rfl (by decide) rfl (scale_effect 1000 q47 live)
    have target : q54.rip + 2#64 + (7 : Word) = address base 63 := by
      change address base 47 + BitVec.ofNat 64 7 + BitVec.ofNat 64 2 + BitVec.ofNat 64 7 = _
      rw [sumAddr, sumAddr, sumAddr]
    have jump : Fetched base q54 [plain base 54] t := by
      refine fetched base 54 q54 t ⟨.jmp (.rel 7), 2⟩ _ image live ?_ rfl (by decide) ?_ ?_
      · change address base 47 + BitVec.ofNat 64 7 = _
        rw [sumAddr]
      · change (address base 47 + BitVec.ofNat 64 7, none, none) = _
        rw [sumAddr]; rfl
      · refine (unconditional q54 7 live (target.symm ▸ exec 63 (by decide))).trans ?_
        rw [target]
    refine ⟨t, ?_, rfl, ?_, rfl, rfl⟩
    · simpa only [convertTrace, if_neg hi] using append load (append compareLimit (append skip (append mul jump)))
    · rw [saturatedMicros, if_neg hi]; rfl

def tested (s : Cpu) (r : GPR) : Cpu :=
  (s.undefBit.2.setFlags (Flags.logic .q (s.regs.get r) s.undefBit.1 s.flags)).setRip
    (s.rip + BitVec.ofNat 64 3)

theorem testReg (s : Cpu) (r : GPR) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg r) (.reg r), 3⟩ s = tested s r := by
  simp [tested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, Regs.get, Value.trunc_q]

theorem testZero (s : Cpu) (r : GPR) : Cc.eval .e (tested s r).flags = decide (s.regs.get r = 0) := by
  change (Flags.logic .q (s.regs.get r) s.undefBit.1 s.flags).zf = _
  apply Bool.eq_iff_iff.mpr
  simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]

private theorem choose (base : Word) (s : Cpu) (ip : s.rip = address base 63)
    (live : s.ms = none) (image : memoryImage base s.mem = byteImage)
    (exec : ∀ off, off < byteImage.length → canonical (address base off) = true) :
    ∃ t, Fetched base s (chooseTrace base s.regs.rcx) t ∧ t.rip = address base 82 ∧
      t.regs.rax = smallerNonzero s.regs.rcx s.regs.rax ∧ projection t = projection s := by
  let q66 := tested s .rcx
  have q66pc : q66.rip = address base 66 := by
    change s.rip + BitVec.ofNat 64 3 = _
    rw [ip, sumAddr]
  have first : Fetched base s [plain base 63] q66 :=
    fetched base 63 s q66 ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩ _
      image live ip rfl (by decide) (by change (s.rip, none, none) = _; rw [ip]; rfl)
      (testReg s .rcx live)
  have flag : Cc.eval .e q66.flags = decide (s.regs.rcx = 0) := testZero s .rcx
  have q66obs : observe ⟨.jcc .e 14,2⟩ q66 = plain base 66 := by
    change (q66.rip, none, none) = _
    rw [q66pc]; rfl
  by_cases localZero : s.regs.rcx = (0 : Word)
  · let t := {q66 with rip := address base 82}
    have target : q66.rip + 2#64 + (↑(14 : Int) : Word) = address base 82 := by
      rw [q66pc]
      change address base 66 + BitVec.ofNat 64 2 + BitVec.ofNat 64 14 = _
      rw [sumAddr, sumAddr]
    have jump : Fetched base q66 [plain base 66] t := by
      refine fetched base 66 q66 t ⟨.jcc .e 14, 2⟩ _ image live q66pc rfl (by decide) q66obs ?_
      refine (jumpTake q66 .e 14 live (flag.trans (decide_eq_true localZero))
        (target.symm ▸ exec 82 (by decide))).trans ?_
      rw [target]
    refine ⟨t, ?_, rfl, ?_, rfl⟩
    · simpa only [chooseTrace, if_pos localZero] using append first jump
    · rw [smallerNonzero, if_pos localZero]; rfl
  · let q68 := {q66 with rip := address base 68}
    let q71 := tested q68 .rax
    let peer := if s.regs.rax = 0 then s.regs.rcx else s.regs.rax
    let q75 := move q71 .rax peer (address base 75)
    let q78 := compare q75 peer s.regs.rcx (address base 78)
    let selected := if s.regs.rcx.toNat < peer.toNat then s.regs.rcx else peer
    let t := move q78 .rax selected (address base 82)
    have skip : Fetched base q66 [plain base 66] q68 := by
      refine fetched base 66 q66 q68 ⟨.jcc .e 14,2⟩ _ image live q66pc rfl (by decide) q66obs ?_
      refine (jumpSkip q66 .e 14 live (flag.trans (decide_eq_false localZero))).trans ?_
      rw [q66pc]
      change {q66 with rip := address base 66 + BitVec.ofNat 64 2} = _
      rw [sumAddr]
    have eval : Fetched base q68 [plain base 68] q71 :=
      fetched base 68 q68 q71 ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ _
        image live rfl rfl (by decide) rfl (testReg q68 .rax live)
    have q71pc : q71.rip = address base 71 := by
      change address base 68 + BitVec.ofNat 64 3 = _
      rw [sumAddr]
    have coalesce : Fetched base q71 [plain base 71] q75 := by
      refine fetched base 71 q71 q75 ⟨.cmov .e .q .rax (.reg .rcx),4⟩ _
        image live q71pc rfl (by decide) ?_ ?_
      · change (q71.rip, none, none) = _
        rw [q71pc]; rfl
      · rw [cmovReg q71 .e .rax .rcx live, q71pc]
        change move q71 .rax _ (address base 71 + BitVec.ofNat 64 4) = _
        rw [sumAddr, show Cc.eval .e q71.flags = decide (s.regs.rax = 0) from testZero q68 .rax]
        simp only [decide_eq_true_eq]
        rfl
    have cmp : Fetched base q75 [plain base 75] q78 := by
      refine fetched base 75 q75 q78 ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩ _
        image live rfl rfl (by decide) rfl ?_
      refine (cmpReg q75 .rax .rcx live).trans ?_
      change compare q75 peer s.regs.rcx (address base 75+BitVec.ofNat 64 3) = _
      rw [sumAddr]
    have minimum : Fetched base q78 [plain base 78] t := by
      refine fetched base 78 q78 t ⟨.cmov .a .q .rax (.reg .rcx),4⟩ _
        image live rfl rfl (by decide) rfl ?_
      rw [cmovReg q78 .a .rax .rcx live]
      change move q78 .rax _ (address base 78+BitVec.ofNat 64 4) = _
      rw [sumAddr, show Cc.eval .a q78.flags = decide (s.regs.rcx.toNat < peer.toNat) from above _ _ _]
      simp only [decide_eq_true_eq]
      rfl
    refine ⟨t, ?_, rfl, ?_, rfl⟩
    · simpa only [chooseTrace, if_neg localZero] using
        append first (append skip (append eval (append coalesce (append cmp minimum))))
    · change selected = _
      by_cases peerZero : s.regs.rax = (0 : Word)
      · simp only [selected, peer, if_pos peerZero, ite_self, smallerNonzero,
          if_neg localZero, peerZero, true_or, if_true]
      · simp only [selected, peer, if_neg peerZero, smallerNonzero, if_neg localZero, peerZero, false_or]

theorem select_equal : SelectExpected := by
  intro base s pc live image exec
  obtain ⟨u, convertRun, upc, micros, rcx, uframe⟩ := convert base s pc live image exec
  have umem : u.mem = s.mem := congrArg Prod.fst uframe
  have ulive : u.ms = none := (congrArg (fun p => p.2.1) uframe).trans live
  obtain ⟨t, chooseRun, tpc, timeout, tframe⟩ := choose base u upc ulive (umem.symm ▸ image) exec
  have total : projection t = projection s := tframe.trans uframe
  rw [rcx] at chooseRun
  refine ⟨t, append convertRun chooseRun, tpc, (congrArg (fun p => p.2.1) total).trans live,
    congrArg Prod.fst total, ?_, congrArg (fun p => p.2.2.1) total,
    congrArg (fun p => p.2.2.2.1) total, congrArg (fun p => p.2.2.2.2.1) total,
    congrArg (fun p => p.2.2.2.2.2.1) total, congrArg (fun p => p.2.2.2.2.2.2.1) total,
    congrArg (fun p => p.2.2.2.2.2.2.2) total⟩
  rw [timeout, micros, rcx]
  rfl

end Quic.IdleReset.X86_64
