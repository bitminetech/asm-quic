import Proofs.QuicAssignIDsX86Select
import Proofs.QuicAssignIDsX86Output

namespace Quic.AssignIDs.X86_64

open X86 Baseline
open Quic.StreamCredit.X86_64 (move flagsAt memAt pcAt allOnes)
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

def writeAt (base : Address) (i n : Nat) (a : Address) : Access :=
  ⟨site base i, n, none, some (a,8)⟩

def commitTrace (base : Address) (b : Layout) (slot : Nat) : List Access :=
  [idle base 19 8, readAt base 20 4 (address b.conn roleOffset), writeAt base 21 4 (b.idWord slot),
    idle base 22 3, writeAt base 23 7 b.openedWord, idle base 24 2]

def CodeApart (base a : Address) : Prop :=
  ∀ i < 8, ∀ j < image.length, address a i ≠ address base j

theorem keepImage {base p v : Address} {m : Mem}
    (h : HasImage base m) (separate : CodeApart base p) :
    HasImage base (m.writeSize .q p v) := by
  intro i hi
  unfold Mem.writeSize
  rw [Quic.StreamCredit.X86_64.writeN_other, h i hi]
  intro j hj
  exact (separate j hj i hi).symm

theorem leaEffect (s : Cpu) (live : s.ms = none) :
    step ⟨.lea .q .r9 {index := some .rcx, scale := .s4},8⟩ s =
      move s .r9 (s.regs.rcx * 4) (address s.rip 8) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Scale.toVal, Cpu.setReg, Cpu.setRip,
    move, address, Value.writeView, Regs.get]

theorem roleEffect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg .r9) (.mem {base := some .rsi, disp := ↑(16 : Int)}),4⟩ s =
      let v := s.regs.r9 ||| s.mem.readSize .q (address s.regs.rsi roleOffset)
      move (flagsAt s.undefBit.2 (Flags.logic .q v s.undefBit.1 s.flags) (address s.rip 4))
        .r9 v (address s.rip 4) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
    Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, allOnes, Value.writeView, Regs.get,
    Cpu.undefBit, address, roleOffset]
  exact ⟨rfl, rfl⟩

theorem incEffect (s : Cpu) (live : s.ms = none) :
    step ⟨.un .inc .q (.reg .rcx),3⟩ s =
      move (flagsAt s (Flags.inc .q s.regs.rcx s.flags) (address s.rip 3))
        .rcx (s.regs.rcx + 1) (address s.rip 3) := by
  simp [move, flagsAt, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Regs.get, Regs.set,
    Value.trunc, Size.mask, allOnes, Flags.addResult, address]

structure LoopRegs (s : Cpu) (b : Layout) (count : Nat) : Prop where
  conn : s.regs.rsi = b.conn
  table : s.regs.rdi = address b.state b.streamOffset
  opened : s.regs.rcx = BitVec.ofNat 64 count

theorem committed {base stop : Address} {s : Cpu} {b : Layout} (ready : Ready base stop s)
    (pc : s.rip = site base 19) (regs : LoopRegs s b count) (slot : Nat) (server : Bool)
    (selected : s.regs.r8 = b.stream slot)
    (role : s.mem.readSize .q (address b.conn roleOffset) = enabled server)
    (idApart : CodeApart base (b.idWord slot)) (countApart : CodeApart base b.openedWord)
    (dest : canonical (site base 4) = true) :
    ∃ t, Walk base stop (commitTrace base b slot) s t ∧ Ready base stop t ∧
      t.rip = site base 4 ∧ LoopRegs t b (count+1) ∧
      t.mem = applyPair b s.mem slot (assignedWord server count) (count+1) ∧
      t.regs.rsp = s.regs.rsp := by
  let v := assignedWord server count
  let a := move s .r9 (s.regs.rcx * 4) (site base 20)
  let d := move (flagsAt a.undefBit.2 (Flags.logic .q v a.undefBit.1 a.flags) (site base 21)) .r9 v (site base 21)
  let e := memAt d (s.mem.writeSize .q (b.idWord slot) v) (site base 22)
  let f := move (flagsAt e (Flags.inc .q e.regs.rcx e.flags) (site base 23))
    .rcx (BitVec.ofNat 64 (count+1)) (site base 23)
  let g := memAt f (applyPair b s.mem slot v (count+1)) (site base 24)
  let t := pcAt g (site base 4)
  have ra : Ready base stop a := ⟨ready.loaded, ready.live, ready.apart⟩
  have rd : Ready base stop d := ⟨ready.loaded, ready.live, ready.apart⟩
  have re : Ready base stop e := ⟨keepImage ready.loaded idApart, ready.live, ready.apart⟩
  have rf : Ready base stop f := ⟨re.loaded, ready.live, ready.apart⟩
  have rg : Ready base stop g := ⟨keepImage re.loaded countApart, ready.live, ready.apart⟩
  have p₁₉ : Walk base stop [idle base 19 8] s a := by
    apply atStep (i := ⟨19, by decide⟩) ready pc
    · change (⟨s.rip,8,none,none⟩ : Access) = _
      rw [pc]
      rfl
    · change step ⟨.lea .q .r9 {index := some .rcx, scale := .s4},8⟩ s = _
      rw [leaEffect _ ready.live, pc]
      change move s .r9 (s.regs.rcx * 4) (address (address base 76) 8) = _
      rw [address_add]
      rfl
  have p₂₀ : Walk base stop [readAt base 20 4 (address b.conn roleOffset)] a d := by
    apply atStep (i := ⟨20, by decide⟩) ra rfl
    · have conn : a.regs.rsi = b.conn := regs.conn
      change observe ⟨.bin .or .q (.reg .r9) (.mem {base := some .rsi, disp := ↑(16 : Int)}),4⟩ a = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, conn, readAt, roleOffset, address]
      exact ⟨rfl, rfl⟩
    · change step ⟨.bin .or .q (.reg .r9) (.mem {base := some .rsi, disp := ↑(16 : Int)}),4⟩ a = _
      rw [roleEffect _ ra.live]
      have ea : a.mem.readSize .q (address a.regs.rsi roleOffset) = enabled server := by
        change s.mem.readSize .q (address s.regs.rsi roleOffset) = _
        rw [regs.conn, role]
      have mul : a.regs.r9 = BitVec.ofNat 64 count <<< 2 := by
        change s.regs.rcx * 4 = _
        rw [regs.opened]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
      rw [ea, mul, BitVec.or_comm, idCalc]
      change move (flagsAt a.undefBit.2 (Flags.logic .q v a.undefBit.1 a.flags)
        (address (address base 84) 4)) .r9 v (address (address base 84) 4) = _
      rw [address_add]
      rfl
  have p₂₁ : Walk base stop [writeAt base 21 4 (b.idWord slot)] d e := by
    apply atStep (i := ⟨21, by decide⟩) rd rfl
    · have ptr : d.regs.r8 = b.stream slot := selected
      change observe ⟨.mov .q (.mem {base := some .r8, disp := ↑(32 : Int)}) (.reg .r9),4⟩ d = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, ptr, writeAt, Layout.idWord, idOffset, address]
      exact ⟨rfl, rfl⟩
    · change step ⟨.mov .q (.mem {base := some .r8, disp := ↑(32 : Int)}) (.reg .r9),4⟩ d = _
      rw [Quic.StreamCredit.X86_64.store d .r9 .r8 32 4 rd.live]
      change memAt d (s.mem.writeSize .q (address s.regs.r8 idOffset) v) (address (address base 88) 4) = _
      rw [selected, address_add]
      rfl
  have p₂₂ : Walk base stop [idle base 22 3] e f := by
    apply atStep (i := ⟨22, by decide⟩) re rfl
    · rfl
    · change step ⟨.un .inc .q (.reg .rcx),3⟩ e = _
      rw [incEffect _ re.live]
      have eq : e.regs.rcx + 1 = BitVec.ofNat 64 (count+1) := by
        change s.regs.rcx + 1 = _
        rw [regs.opened, BitVec.ofNat_add]
        rfl
      have next : address e.rip 3 = site base 23 := address_add base 92 3
      rw [eq, next]
  have p₂₃ : Walk base stop [writeAt base 23 7 b.openedWord] f g := by
    apply atStep (i := ⟨23, by decide⟩) rf rfl
    · have conn : f.regs.rsi = b.conn := regs.conn
      change observe ⟨.mov .q (.mem {base := some .rsi, disp := ↑(2152 : Int)}) (.reg .rcx),7⟩ f = _
      simp [observe, Ea.addr, Ea.offset, Regs.get, conn, writeAt, Layout.openedWord, openedOffset, address]
      exact ⟨rfl, rfl⟩
    · change step ⟨.mov .q (.mem {base := some .rsi, disp := ↑(2152 : Int)}) (.reg .rcx),7⟩ f = _
      rw [Quic.StreamCredit.X86_64.store f .rcx .rsi 2152 7 rf.live]
      change memAt f ((s.mem.writeSize .q (b.idWord slot) v).writeSize .q
        (address s.regs.rsi openedOffset) (BitVec.ofNat 64 (count+1))) (address (address base 95) 7) = _
      rw [regs.conn, address_add]
      rfl
  have p₂₄ : Walk base stop [idle base 24 2] g t := by
    apply atStep (i := ⟨24, by decide⟩) rg rfl
    · rfl
    · change step ⟨.jmp (.rel ↑(-84 : Int)),2⟩ g = pcAt g (site base 4)
      have target : g.rip + 2#64 + (↑(-84 : Int) : Word) = site base 4 :=
        siteJump base 24 4 2 (-84) (by decide)
      exact jumpEffect g (-84) rg.live (site base 4) target dest
  exact ⟨t, p₁₉.append (p₂₀.append (p₂₁.append (p₂₂.append (p₂₃.append p₂₄)))),
    ⟨rg.loaded, rg.live, rg.apart⟩, rfl, ⟨regs.conn, regs.table, rfl⟩, rfl, rfl⟩

end Quic.AssignIDs.X86_64
