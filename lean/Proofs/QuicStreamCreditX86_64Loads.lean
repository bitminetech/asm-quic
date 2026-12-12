import Proofs.QuicStreamCreditX86_64Math

namespace Quic.StreamCredit.X86_64
open X86 Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def Side.firstLoad (side : Side) : Nat := side.math - 18

def Side.stateReg : Side → GPR
  | .stream => .rdx
  | .connection => .rsi

def Side.windowOffset : Side → Nat
  | .stream => configStreamOffset
  | .connection => configConnectionOffset

def Side.doneOffset : Side → Nat
  | .stream => streamDoneOffset
  | .connection => connectionDoneOffset

def Side.maxOffset : Side → Nat
  | .stream => streamMaxOffset
  | .connection => connectionMaxOffset

def Side.flagsOffset : Side → Nat
  | .stream => streamFlagsOffset
  | .connection => connectionFlagsOffset

def Side.slot (side : Side) (b : Buffers) : Address :=
  match side with
  | .stream => b.stream
  | .connection => b.connection

def Side.loadTrace (side : Side) (b : Address) (buf : Buffers) : List Access :=
  [loadAt b side.firstLoad 4 (address buf.config side.windowOffset),
    loadAt b (side.firstLoad + 4) 7 (address (side.slot buf) side.doneOffset),
    loadAt b (side.firstLoad + 11) 7 (address (side.slot buf) side.maxOffset)]

theorem loadBlock (d : Side) (b r : Address) (s : Cpu)
    (ready : Ready b r s) (start : s.rip = address b d.firstLoad) :
    let win := s.mem.readSize .q (address (buffers s).config d.windowOffset)
    let done := s.mem.readSize .q (address (d.slot (buffers s)) d.doneOffset)
    let limit := s.mem.readSize .q (address (d.slot (buffers s)) d.maxOffset)
    ∃ t, Walk b r (d.loadTrace b (buffers s)) s t ∧
      t.rip = address b d.math ∧ t.ms = none ∧ t.mem = s.mem ∧
      t.regs.rcx = win ∧ t.regs.r8 = done ∧ t.regs.r9 = limit ∧
      buffers t = buffers s ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rax = s.regs.rax ∧ t.regs.r11 = s.regs.r11 ∧ preserved s t := by
  intro win done limit
  let i := d.firstLoad
  let q1 := move s .rcx win (address b (i+4))
  let q2 := move q1 .r8 done (address b (i+11))
  let t := move q2 .r9 limit (address b d.math)
  have w0 : Walk b r [loadAt b i 4 (address (buffers s).config d.windowOffset)] s q1 := by
    apply atStep ready (off := i) start (bs := [0x48,0x8b,0x4f,UInt8.ofNat d.windowOffset])
      (op := ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := Int.ofNat d.windowOffset}),4⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 6) (by decide) | exact List.getElem_mem (l := sites) (n := 23) (by decide))
    · cases d <;> simp [observe, loadAt, Ea.addr, Ea.offset, start, address, buffers, Regs.get, i] <;> decide
    · rw [load s .rcx .rdi (Int.ofNat d.windowOffset) 4 ready.live, start, address_add]
      cases d <;> rfl
  have w1 : Walk b r [loadAt b (i+4) 7 (address (d.slot (buffers s)) d.doneOffset)] q1 q2 := by
    apply atStep (ready.same (t := q1) rfl rfl) (off := i+4) rfl
      (bs := [0x4c,0x8b,(match d with | .stream => 0x82 | .connection => 0x86),
        UInt8.ofNat d.doneOffset, UInt8.ofNat (d.doneOffset / 256),0,0])
      (op := ⟨.mov .q (.reg .r8) (.mem {base := some d.stateReg, disp := Int.ofNat d.doneOffset}),7⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 7) (by decide) | exact List.getElem_mem (l := sites) (n := 24) (by decide))
    · cases d <;> simp [observe, loadAt, Ea.addr, Ea.offset, address, buffers, Regs.get, Regs.set,
        q1, move, Side.stateReg, Side.slot, i] <;> decide
    · rw [load q1 .r8 d.stateReg (Int.ofNat d.doneOffset) 7 ready.live]
      have pc : q1.rip = address b (i+4) := rfl
      rw [pc, address_add]
      cases d <;> rfl
  have w2 : Walk b r [loadAt b (i+11) 7 (address (d.slot (buffers s)) d.maxOffset)] q2 t := by
    apply atStep (ready.same (t := q2) rfl rfl) (off := i+11) rfl
      (bs := [0x4c,0x8b,(match d with | .stream => 0x8a | .connection => 0x8e),
        UInt8.ofNat d.maxOffset, UInt8.ofNat (d.maxOffset / 256),0,0])
      (op := ⟨.mov .q (.reg .r9) (.mem {base := some d.stateReg, disp := Int.ofNat d.maxOffset}),7⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 8) (by decide) | exact List.getElem_mem (l := sites) (n := 25) (by decide))
    · cases d <;> simp [observe, loadAt, Ea.addr, Ea.offset, address, buffers, Regs.get, Regs.set,
        q2, q1, move, Side.stateReg, Side.slot, i] <;> decide
    · rw [load q2 .r9 d.stateReg (Int.ofNat d.maxOffset) 7 ready.live]
      have pc : q2.rip = address b (i+11) := rfl
      rw [pc, address_add]
      cases d <;> rfl
  refine ⟨t, w0.append (w1.append w2), rfl, ready.live, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨?_, rfl, rfl, rfl⟩
  intro reg rax rcx r8 r9 r10 r11 rsp
  cases reg <;> simp_all [t, q2, q1, move, Regs.get, Regs.set]

end Quic.StreamCredit.X86_64
