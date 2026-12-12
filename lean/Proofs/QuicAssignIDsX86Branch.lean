import Proofs.QuicAssignIDsX86Setup

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.StreamCredit.X86_64 (flagsAt pcAt branch move carry)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def guardTrace (base : Address) (b : Layout) : List Access :=
  [readAt base 4 7 (address b.conn peerLimitOffset), idle base 5 2]

theorem guard {base stop : Address} {b : Layout} {s : Cpu} {opened limit : Word}
    (ready : Ready base stop s) (pc : s.rip = site base 4)
    (dest : canonical (site base 25) = true)
    (conn : s.regs.rsi = b.conn) (count : s.regs.rcx = opened)
    (peer : s.mem.readSize .q (address b.conn peerLimitOffset) = limit) :
    ∃ t, Walk base stop (guardTrace base b) s t ∧
      Ready base stop t ∧ t.rip = site base (if limit ≤ opened then 25 else 6) ∧
      t.mem = s.mem ∧ t.regs = s.regs := by
  let a := flagsAt s (Flags.sub .q opened limit s.flags) (site base 5)
  let t := pcAt a (site base (if limit ≤ opened then 25 else 6))
  have readyA : Ready base stop a := ⟨ready.loaded, ready.live, ready.apart⟩
  have p₄ : Walk base stop [readAt base 4 7 (address b.conn peerLimitOffset)] s a := by
    apply atStep (i := ⟨4, by decide⟩) ready pc
    · change observe ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi, disp := ↑(2080 : Int)}),7⟩ s = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, conn, pc, readAt, peerLimitOffset, address]
      rfl
    · change step ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsi, disp := ↑(2080 : Int)}),7⟩ s = _
      rw [cmpMem s .rcx .rsi 2080 ready.live]
      have next : address s.rip 7 = site base 5 := by
        rw [pc]
        exact address_add base 20 7
      rw [next]
      change flagsAt s (Flags.sub .q s.regs.rcx
        (s.mem.readSize .q (address s.regs.rsi peerLimitOffset)) s.flags) (site base 5) = _
      rw [count, conn, peer]
  have p₅ : Walk base stop [idle base 5 2] a t := by
    apply atStep (i := ⟨5, by decide⟩) readyA rfl
    · rfl
    · change step ⟨.jcc .ae ↑(75 : Int),2⟩ a = _
      have target : a.rip + 2#64 + (↑(75 : Int) : Word) = site base 25 := by
        change address (address (address base 27) 2) 75 = address base 104
        rw [address_add, address_add]
      rw [branch a .ae 75 2 readyA.live (target ▸ dest)]
      have flag : Cc.eval .ae a.flags = decide (limit ≤ opened) := by
        change (!(Flags.sub .q opened limit s.flags).cf) = _
        rw [carry]
        apply Bool.eq_iff_iff.mpr
        simp [BitVec.le_def]
      rw [flag]
      by_cases enough : limit ≤ opened
      · simp only [enough, decide_true, if_true, target, t]
      · simp only [enough, decide_false, Bool.false_eq_true, if_false, t]
        congr 1
        change address (address base 27) 2 + 0#64 = address base 29
        rw [BitVec.add_zero, address_add]
  exact ⟨t, p₄.append p₅, ⟨ready.loaded, ready.live, ready.apart⟩, rfl, rfl, rfl⟩

def clearRegState (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  move (flagsAt s.undefBit.2 (Flags.logic .d 0 s.undefBit.1 s.flags) pc) r 0 pc

theorem clearReg (s : Cpu) (r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg r) (.reg r), n⟩ s = clearRegState s r (address s.rip n) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, clearRegState, address,
    flagsAt, move, Cpu.writeOperand, Cpu.setReg, Value.trunc, Value.writeView, Size.mask]

def exitTrace (base stack : Address) : List Access := [idle base 25 2, readAt base 26 1 stack]

theorem finish {base stop : Address} {s : Cpu} (ready : Ready base stop s)
    (pc : s.rip = site base 25) (ret : s.mem.readSize .q s.regs.rsp = stop)
    (canonicalReturn : canonical stop = true) :
    ∃ t, Walk base stop (exitTrace base s.regs.rsp) s t ∧
      t.rip = stop ∧ t.regs.rax = 0 ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.mem = s.mem ∧ t.ms = none := by
  let a := clearRegState s .rax (site base 26)
  let t := {a with regs := {a.regs with rsp := a.regs.rsp + 8}, rip := stop}
  have readyA : Ready base stop a := ⟨ready.loaded, ready.live, ready.apart⟩
  have p₂₅ : Walk base stop [idle base 25 2] s a := by
    apply atStep (i := ⟨25, by decide⟩) ready pc
    · change (⟨s.rip,2,none,none⟩ : Access) = _
      rw [pc]
      rfl
    · change step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩ s = _
      rw [clearReg _ _ _ ready.live, pc]
      change clearRegState s .rax (address (address base 104) 2) = _
      rw [address_add]
      rfl
  have p₂₆ : Walk base stop [readAt base 26 1 s.regs.rsp] a t := by
    apply atStep (i := ⟨26, by decide⟩) readyA rfl
    · rfl
    · change step ⟨.ret,1⟩ a = t
      have retA : a.mem.readSize .q a.regs.rsp = stop := ret
      simp only [step, Cpu.stopped, readyA.live, Option.isSome_none, Bool.false_eq_true,
        if_false, Op.lockIllegal]
      simp [Cpu.setReg, Cpu.readMem, Regs.get, Regs.set, canonicalReturn, Value.writeView, retA, t]
  exact ⟨t, p₂₅.append p₂₆, rfl, rfl, rfl, rfl, ready.live⟩

end Quic.AssignIDs.X86_64
