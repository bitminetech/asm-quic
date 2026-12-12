import Proofs.QuicAssignIDsX86Scan

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.StreamCredit.X86_64 (move flagsAt pcAt branch compareZero allOnes)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def locatorTrace (base : Address) (b : Layout) : List Access :=
  [readAt base 6 7 (address b.conn headOffset), idle base 7 3]

theorem locator {base stop : Address} {s : Cpu} {b : Layout} (ready : Ready base stop s)
    (pc : s.rip = site base 6) (conn : s.regs.rsi = b.conn) (rows : List Flag)
    (head : s.mem.readSize .q (address b.conn headOffset) = linkWord rows.head?) :
    ∃ t, Walk base stop (locatorTrace base b) s t ∧ Ready base stop t ∧
      t.rip = site base 8 ∧ t.regs.rdx = linkWord rows.head? ∧ t.regs.r8 = 0 ∧ ScanFrame s t := by
  let a := move s .rdx (linkWord rows.head?) (site base 7)
  let t := clearRegState a .r8 (site base 8)
  have readyA : Ready base stop a := ⟨ready.loaded, ready.live, ready.apart⟩
  have p₆ : Walk base stop [readAt base 6 7 (address b.conn headOffset)] s a := by
    apply atStep (i := ⟨6, by decide⟩) ready pc
    · change observe ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := ↑(2184 : Int)}),7⟩ s = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, conn, pc, readAt, headOffset, address]
      rfl
    · change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsi, disp := ↑(2184 : Int)}),7⟩ s = _
      rw [Quic.StreamCredit.X86_64.load s .rdx .rsi 2184 7 ready.live, pc]
      change move s .rdx (s.mem.readSize .q (address s.regs.rsi headOffset))
        (address (address base 29) 7) = _
      rw [conn, head, address_add]
      rfl
  have p₇ : Walk base stop [idle base 7 3] a t := by
    apply atStep (i := ⟨7, by decide⟩) readyA rfl
    · rfl
    · change step ⟨.bin .xor .d (.reg .r8) (.reg .r8),3⟩ a = _
      rw [clearReg _ _ _ readyA.live]
      change clearRegState a .r8 (address (address base 36) 3) = _
      rw [address_add]
      rfl
  refine ⟨t, p₆.append p₇, ⟨ready.loaded, ready.live, ready.apart⟩, rfl, rfl, rfl,
    ?_, rfl, rfl, rfl, rfl⟩
  intro reg notRdx notR8 _
  cases reg <;> simp_all [t, clearRegState, a, move, flagsAt, Regs.set, Regs.get, Cpu.undefBit]

def testSelected (s : Cpu) (next : Address) : Cpu :=
  flagsAt s.undefBit.2 (Flags.logic .q s.regs.r8 s.undefBit.1 s.flags) next

theorem selectedEffect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩ s = testSelected s (address s.rip 3) := by
  simp [testSelected, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, allOnes,
    address]

theorem selectResult {base stop : Address} {s : Cpu} (ready : Ready base stop s)
    (pc : s.rip = site base 17) (dest : canonical (site base 25) = true) :
    ∃ t, Walk base stop [idle base 17 3, idle base 18 2] s t ∧
      Ready base stop t ∧ t.rip = site base (if s.regs.r8 = 0 then 25 else 19) ∧
      t.regs = s.regs ∧ ScanFrame s t := by
  let a := testSelected s (site base 18)
  let t := pcAt a (site base (if s.regs.r8 = 0 then 25 else 19))
  have readyA : Ready base stop a := ⟨ready.loaded, ready.live, ready.apart⟩
  have p₁₇ : Walk base stop [idle base 17 3] s a := by
    apply atStep (i := ⟨17, by decide⟩) ready pc
    · change (⟨s.rip,3,none,none⟩ : Access) = _
      rw [pc]
      rfl
    · change step ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩ s = _
      rw [selectedEffect _ ready.live, pc]
      change testSelected s (address (address base 71) 3) = _
      rw [address_add]
      rfl
  have p₁₈ : Walk base stop [idle base 18 2] a t := by
    apply atStep (i := ⟨18, by decide⟩) readyA rfl
    · rfl
    · change step ⟨.jcc .e ↑(28 : Int),2⟩ a = _
      have target : a.rip + 2#64 + (↑(28 : Int) : Word) = site base 25 :=
        siteJump base 18 25 2 28 (by decide)
      rw [branch a .e 28 2 readyA.live (target ▸ dest)]
      have flag : Cc.eval .e a.flags = (s.regs.r8 == 0) := by
        simp [a, testSelected, flagsAt, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero,
          Value.trunc, Size.mask, allOnes]
      rw [flag]
      by_cases empty : s.regs.r8 = 0
      · simp only [empty, beq_self_eq_true, if_true, target, t]
      · simp only [beq_eq_false_iff_ne.mpr empty, empty, Bool.false_eq_true, if_false, t]
        congr 1
        change address (address base 74) 2 + 0#64 = address base 76
        rw [BitVec.add_zero, address_add]
  exact ⟨t, p₁₇.append p₁₈, ⟨ready.loaded, ready.live, ready.apart⟩, rfl, rfl,
    fun _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

end Quic.AssignIDs.X86_64
