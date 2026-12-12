import Proofs.QuicStreamCreditX86_64Memory

namespace Quic.StreamCredit.X86_64
open X86 Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def writeAt (b : Address) (off len : Nat) (p : Address) : Access :=
  ⟨address b off, len, none, some (p, 8)⟩

def Side.flag : Side → Word
  | .stream => maxStreamData
  | .connection => maxData

def Side.maxAddress (side : Side) (b : Buffers) : Address := address (side.slot b) side.maxOffset
def Side.flagsAddress (side : Side) (b : Buffers) : Address := address (side.slot b) side.flagsOffset

def Side.flagsReadTrace (side : Side) (b : Address) (buf : Buffers) : List Access :=
  match side with
  | .stream => []
  | .connection => [loadAt b 152 4 (side.flagsAddress buf)]

def Side.commitTrace (side : Side) (b : Address) (buf : Buffers) : List Access :=
  [writeAt b (side.math+30) 7 (side.maxAddress buf)] ++ side.flagsReadTrace b buf ++
  [plain b (side.skip-10) 6, writeAt b (side.skip-4) 4 (side.flagsAddress buf)]

def Side.commitMemory (side : Side) (mem : Mem) (b : Buffers) (max flags : Word) : Mem :=
  (mem.writeSize .q (side.maxAddress b) max).writeSize .q (side.flagsAddress b) (flags ||| side.flag)

theorem commitBlock (d : Side) (b r : Address) (s : Cpu)
    (ready : Ready b r s) (start : s.rip = address b (d.math+30))
    (value flags : Word) (lim : s.regs.r8 = value)
    (flagReg : d = .stream → s.regs.rax = flags)
    (flagMem : d = .connection → s.mem.readSize .q (d.flagsAddress (buffers s)) = flags)
    (within : CodeApart b (d.maxAddress (buffers s)) 8)
    (apart : ApartWords (d.flagsAddress (buffers s)) (d.maxAddress (buffers s))) :
    ∃ t, Walk b r (d.commitTrace b (buffers s)) s t ∧
      t.rip = address b d.skip ∧ t.ms = none ∧
      t.mem = d.commitMemory s.mem (buffers s) value flags ∧
      buffers t = buffers s ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r11 = s.regs.r11 ∧ preserved s t := by
  let i := d.math+30
  let mid := s.mem.writeSize .q (d.maxAddress (buffers s)) value
  let q1 := memAt s mid (address b (i+7))
  have w0 : Walk b r [writeAt b i 7 (d.maxAddress (buffers s))] s q1 := by
    apply atStep ready (off := i) start
      (bs := [0x4c,0x89,(match d with | .stream => 0x82 | .connection => 0x86),
        UInt8.ofNat d.maxOffset,UInt8.ofNat (d.maxOffset / 256),0,0])
      (op := ⟨.mov .q (.mem {base := some d.stateReg, disp := Int.ofNat d.maxOffset}) (.reg .r8),7⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 20) (by decide) | exact List.getElem_mem (l := sites) (n := 37) (by decide))
    · cases d <;> simp [observe, writeAt, Ea.addr, Ea.offset, start, address, buffers, Regs.get,
        Side.maxAddress, Side.slot, Side.stateReg, i] <;> decide
    · rw [store s .r8 d.stateReg (Int.ofNat d.maxOffset) 7 ready.live, start, address_add]
      change memAt s (s.mem.writeSize .q _ s.regs.r8) (address b (i+7)) = q1
      rw [lim]
      cases d <;> rfl
  have ready1 : Ready b r q1 := ⟨keepImage ready.loaded within, ready.live, ready.apart, ready.canonical⟩
  let q2 := move q1 .rax flags (address b (d.skip-10))
  have reads : Walk b r (d.flagsReadTrace b (buffers s)) q1 q2 := by
    cases d
    · have eq : q1 = q2 := by
        have a := flagReg rfl
        simp only [q2, q1, move, memAt, ← a]
        cases s.regs <;> rfl
      rw [← eq]
      exact .nil _
    · have p1 : q1.rip = address b 152 := rfl
      apply atStep ready1 p1 (bs := [0x48,0x8b,0x46,0x48])
        (op := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi,disp := 72}),4⟩)
        (by exact List.getElem_mem (l := sites) (n := 38) (by decide))
      · simp [observe, loadAt, Ea.addr, Ea.offset, address, buffers, Regs.get,
          q1, memAt, Side.flagsAddress, Side.slot, Side.flagsOffset, connectionFlagsOffset, i, Side.math]
      · erw [load q1 .rax .rsi 72 4 ready.live, p1, address_add]
        have h : q1.mem.readSize .q (address (buffers s).connection 72) = flags :=
          (readWordOther s.mem _ _ value apart).trans (flagMem rfl)
        rw [show (↑(72 : Int) : Val) = 72#64 by decide]
        change move q1 .rax (q1.mem.readSize .q (address (buffers s).connection 72))
          (address b 156) = q2
        rw [h]
        rfl
  let updated := flags ||| d.flag
  let q3 := move (flagsAt q2.undefBit.2 (logicFlags q2 updated) (address b (d.skip-4)))
    .rax updated (address b (d.skip-4))
  have update : Walk b r [plain b (d.skip-10) 6] q2 q3 := by
    apply atStep (ready1.same (t := q2) rfl rfl) (off := d.skip-10) rfl
      (bs := [0x48,0x0d,(match d with | .stream => 0 | .connection => 128),
        (match d with | .stream => 16 | .connection => 0),0,0])
      (op := ⟨.bin .or .q (.reg .rax) (.imm (Int.ofNat d.flag.toNat)),6⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 21) (by decide) | exact List.getElem_mem (l := sites) (n := 39) (by decide))
    · rfl
    · rw [immOr q2 .rax (Int.ofNat d.flag.toNat) 6 ready.live]
      have eq : (↑(Int.ofNat d.flag.toNat) : Val) = d.flag := by cases d <;> decide
      rw [eq]
      have pc : q2.rip = address b (d.skip-10) := rfl
      rw [pc, address_add]
      cases d <;> rfl
  let t := memAt q3 (d.commitMemory s.mem (buffers s) value flags) (address b d.skip)
  have write : Walk b r [writeAt b (d.skip-4) 4 (d.flagsAddress (buffers s))] q3 t := by
    apply atStep (ready1.same (t := q3) rfl rfl) (off := d.skip-4) rfl
      (bs := [0x48,0x89,(match d with | .stream => 0x42 | .connection => 0x46),UInt8.ofNat d.flagsOffset])
      (op := ⟨.mov .q (.mem {base := some d.stateReg, disp := Int.ofNat d.flagsOffset}) (.reg .rax),4⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 22) (by decide) | exact List.getElem_mem (l := sites) (n := 40) (by decide))
    · cases d <;> simp [observe, writeAt, Ea.addr, Ea.offset, address, buffers, Regs.get, Regs.set,
        q3, q2, q1, move, flagsAt, memAt, Cpu.undefBit, Side.flagsAddress, Side.slot, Side.stateReg] <;> decide
    · rw [store q3 .rax d.stateReg (Int.ofNat d.flagsOffset) 4 ready.live]
      have pc : q3.rip = address b (d.skip-4) := rfl
      rw [pc, address_add]
      cases d <;> rfl
  refine ⟨t, ?_, rfl, ready.live, rfl, rfl, rfl, rfl, ?_⟩
  · simpa only [Side.commitTrace, i, List.append_assoc] using w0.append (reads.append (update.append write))
  · refine ⟨?_, rfl, rfl, rfl⟩
    intro reg rax rcx r8 r9 r10 r11 rsp
    cases reg <;> simp_all [t, q3, q2, q1, move, flagsAt, memAt, Cpu.undefBit, Regs.get, Regs.set]

end Quic.StreamCredit.X86_64
