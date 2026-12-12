import Proofs.QuicDerSigPutX86_64Second

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address event readAt writeAt region contains_address address_add)
open Quic.DerIntPut.X86_64 (ByteFrame)

def finishTrace (b frame dst written : Address) : List Access :=
  [readAt b 65 (address frame 32) 8, readAt b 70 (address frame 40) 8,
    readAt b 75 (address frame 16) 8, writeAt b 80 dst 1, writeAt b 83 (dst+1) 1,
    event b 86, readAt b 90 (address frame 24) 8, writeAt b 95 written 8,
    event b 98, event b 100, readAt b 104 (address frame 48) 8]

def finishState (b : Address) (s : Cpu) : Cpu :=
  scalar b (scalar b (scalar b (scalar b (scalar b (scalar b
    (scalar b (scalar b (scalar b (scalar b (scalar b s 14) 15) 16) 17) 18) 19) 20) 21) 22) 23) 24

structure FinishInput (base frame : Address) (s : Cpu) : Prop where
  pc : s.rip = address base 65
  sp : s.regs.rsp = frame+8
  live : s.ms = none
  image : HasImage base s.mem
  headerValid : (region (s.mem.readSize .q (address frame 16)) 2).Valid
  countValid : (region (s.mem.readSize .q (address frame 24)) 8).Valid
  stackOutside : ∀ i < 8, ∀ j ∈ [16, 24, 48], let a := address (address frame j) i
    ¬ ((region (s.mem.readSize .q (address frame 16)) 2).Contains a ∨
      (region (s.mem.readSize .q (address frame 24)) 8).Contains a)
  codeOutside : ∀ i < imageX86_64.length, let a := address base i
    ¬ ((region (s.mem.readSize .q (address frame 16)) 2).Contains a ∨
      (region (s.mem.readSize .q (address frame 24)) 8).Contains a)
  targetCanonical : canonical (base-96) = true
  retCanonical : canonical (s.mem.readSize .q (address frame 48)) = true

theorem finishSegment {b integer frame : Address} {s : Cpu} (e : FinishInput b frame s) :
    let t := finishState b s
    let n := s.mem.readSize .q (address frame 32) + s.mem.readSize .q (address frame 40)
    let dst := s.mem.readSize .q (address frame 16)
    let cnt := s.mem.readSize .q (address frame 24)
    Executes b integer (finishTrace b frame dst cnt) s t ∧
    t.ms = none ∧ t.rip = s.mem.readSize .q (address frame 48) ∧ t.regs.rsp = address frame 56 ∧
    t.regs.rax = 0 ∧ t.mem =
      (((s.mem.writeSize .b dst 0x30).writeSize .b (dst+1) (n &&& 255)).writeSize .q cnt (n+2)) := by
  dsimp only
  let n := s.mem.readSize .q (address frame 32) + s.mem.readSize .q (address frame 40)
  let dst := s.mem.readSize .q (address frame 16)
  let cnt := s.mem.readSize .q (address frame 24)
  let Allowed := fun a => (region dst 2).Contains a ∨ (region cnt 8).Contains a
  let s13 := s
  let s14 := scalar b s13 14
  let s15 := scalar b s14 15
  let s16 := scalar b s15 16
  let s17 := scalar b s16 17
  let s18 := scalar b s17 18
  let s19 := scalar b s18 19
  let s20 := scalar b s19 20
  let s21 := scalar b s20 21
  let s22 := scalar b s21 22
  let s23 := scalar b s22 23
  let s24 := scalar b s23 24

  have spAt (j : Nat) : s.regs.rsp + BitVec.ofNat 64 j = address frame (8+j) := by
    rw [e.sp]
    unfold address
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have dstReg : s16.regs.rsi = dst := by
    change s.mem.readSize .q (s.regs.rsp+8#64) = dst
    rw [spAt 8]
  have length : s15.regs.rax = n := by
    change s.mem.readSize .q (s.regs.rsp+24#64) + s.mem.readSize .q (s.regs.rsp+32#64) = n
    rw [spAt 24, spAt 32]
  have m17 : s17.mem = s.mem.writeSize .b dst 0x30 := by
    change s.mem.writeSize .b s16.regs.rsi 0x30 = _
    rw [dstReg]
  have m18 : s18.mem = s17.mem.writeSize .b (dst+1) (n &&& 255) := by
    change s17.mem.writeSize .b (s16.regs.rsi+1) (s15.regs.rax &&& 255) = _
    rw [dstReg, length]
  have f17 : ByteFrame Allowed s.mem s17.mem := by
    rw [m17]
    have h := contains_address e.headerValid (show 0 < 2 by decide)
    rw [Quic.DerIntPut.address_zero] at h
    exact ByteFrame.byte (.inl h)
  have f18 : ByteFrame Allowed s17.mem s18.mem := by
    rw [m18]
    exact ByteFrame.byte (.inl (contains_address e.headerValid (show 1 < 2 by decide)))
  have h18 := f17.trans f18
  have kept (j : Nat) (h : j ∈ [16,24,48]) :
      s18.mem.readSize .q (address frame j) = s.mem.readSize .q (address frame j) :=
    wordFrame h18 _ (fun i hi => e.stackOutside i hi j h)
  have cntReg : s20.regs.rdx = cnt := by
    change s18.mem.readSize .q (s.regs.rsp+16#64) = cnt
    rw [spAt 16, kept 24 (by decide)]
  have m21 : s21.mem = s18.mem.writeSize .q cnt (n+2) := by
    change s18.mem.writeSize .q s20.regs.rdx ((s15.regs.rax+2) &&& 18446744073709551615#64) = _
    rw [cntReg, length, show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
  have f21 : ByteFrame Allowed s18.mem s21.mem := by
    rw [m21]
    exact ByteFrame.word (fun i hi => .inr (contains_address e.countValid hi))
  have h21 := h18.trans f21
  have img17 := wrapperImageFrame e.image f17 e.codeOutside
  have img18 := wrapperImageFrame e.image h18 e.codeOutside
  have img21 := wrapperImageFrame e.image h21 e.codeOutside
  have sp23 : s23.regs.rsp = address frame 48 := spAt 40
  have ret : s23.mem.readSize .q s23.regs.rsp = s.mem.readSize .q (address frame 48) := by
    rw [sp23]
    exact wordFrame h21 _ (fun i hi => e.stackOutside i hi 48 (by decide))
  have p14 : s13.rip = address b (offset ⟨14, by decide⟩) := e.pc
  have e14 := executesStep b integer s13 ⟨14, by decide⟩ e.image e.live p14 e.targetCanonical (by intro h; contradiction)
  have o14 : observe (inst ⟨14, by decide⟩) s13 = readAt b 65 (address frame 32) 8 := by
    change observe ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s13 = _
    simp only [observe, Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, if_false,
      show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s13.rip (some ((s.regs.rsp+24#64), 8)) none = _
    rw [spAt 24]
    rw [e.pc]
    rfl
  rw [o14] at e14
  have p15 : s14.rip = address b (offset ⟨15, by decide⟩) := rfl
  have e15 := executesStep b integer s14 ⟨15, by decide⟩ e.image e.live p15 e.targetCanonical (by intro h; contradiction)
  have o15 : observe (inst ⟨15, by decide⟩) s14 = readAt b 70 (address frame 40) 8 := by
    change observe ⟨.bin .add .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ s14 = _
    simp only [observe, Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, if_false,
      show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s14.rip (some ((s.regs.rsp+32#64), 8)) none = _
    rw [spAt 32]
    rfl
  rw [o15] at e15
  have p16 : s15.rip = address b (offset ⟨16, by decide⟩) := rfl
  have e16 := executesStep b integer s15 ⟨16, by decide⟩ e.image e.live p16 e.targetCanonical (by intro h; contradiction)
  have o16 : observe (inst ⟨16, by decide⟩) s15 = readAt b 75 (address frame 16) 8 := by
    change observe ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s15 = _
    simp only [observe, Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, if_false,
      show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s15.rip (some ((s.regs.rsp+8#64), 8)) none = _
    rw [spAt 8]
    rfl
  rw [o16] at e16
  have p17 : s16.rip = address b (offset ⟨17, by decide⟩) := rfl
  have e17 := executesStep b integer s16 ⟨17, by decide⟩ e.image e.live p17 e.targetCanonical (by intro h; contradiction)
  have o17 : observe (inst ⟨17, by decide⟩) s16 = writeAt b 80 dst 1 := by
    change observe ⟨.mov .b (.mem {base := some .rsi}) (.imm 0x30), 3⟩ s16 = _
    simp only [observe, Quic.DerIntPut.X86_64.observe, Ea.addr, Ea.offset,
      Regs.get, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      Bool.false_eq_true, if_false, show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s16.rip none (some (s16.regs.rsi, 1)) = _
    rw [dstReg]
    rfl
  rw [o17] at e17
  have p18 : s17.rip = address b (offset ⟨18, by decide⟩) := rfl
  have e18 := executesStep b integer s17 ⟨18, by decide⟩ img17 e.live p18 e.targetCanonical (by intro h; contradiction)
  have o18 : observe (inst ⟨18, by decide⟩) s17 = writeAt b 83 (dst+1) 1 := by
    change observe ⟨.mov .b (.mem {base := some .rsi, disp := 1}) (.reg .rax), 3⟩ s17 = _
    simp only [observe, Quic.DerIntPut.X86_64.observe, Ea.addr, Ea.offset,
      Regs.get, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      Bool.false_eq_true, if_false, show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s17.rip none (some ((s16.regs.rsi+1), 1)) = _
    rw [dstReg]
    rfl
  rw [o18] at e18
  have p19 : s18.rip = address b (offset ⟨19, by decide⟩) := rfl
  have e19 := executesStep b integer s18 ⟨19, by decide⟩ img18 e.live p19 e.targetCanonical (by intro h; contradiction)
  have o19 : observe (inst ⟨19, by decide⟩) s18 = event b 86 := by
    rfl
  rw [o19] at e19
  have p20 : s19.rip = address b (offset ⟨20, by decide⟩) := rfl
  have e20 := executesStep b integer s19 ⟨20, by decide⟩ img18 e.live p20 e.targetCanonical (by intro h; contradiction)
  have o20 : observe (inst ⟨20, by decide⟩) s19 = readAt b 90 (address frame 24) 8 := by
    change observe ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 16}), 5⟩ s19 = _
    simp only [observe, Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, if_false,
      show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s19.rip (some ((s.regs.rsp+16#64), 8)) none = _
    rw [spAt 16]
    rfl
  rw [o20] at e20
  have p21 : s20.rip = address b (offset ⟨21, by decide⟩) := rfl
  have e21 := executesStep b integer s20 ⟨21, by decide⟩ img18 e.live p21 e.targetCanonical (by intro h; contradiction)
  have o21 : observe (inst ⟨21, by decide⟩) s20 = writeAt b 95 cnt 8 := by
    change observe ⟨.mov  .q (.mem {base := some .rdx}) (.reg .rax), 3⟩ s20 = _
    simp only [observe, Quic.DerIntPut.X86_64.observe, Ea.addr, Ea.offset,
      Regs.get, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      Bool.false_eq_true, if_false, show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s20.rip none (some (s20.regs.rdx, 8)) = _
    rw [cntReg]
    rfl
  rw [o21] at e21
  have p22 : s21.rip = address b (offset ⟨22, by decide⟩) := rfl
  have e22 := executesStep b integer s21 ⟨22, by decide⟩ img21 e.live p22 e.targetCanonical (by intro h; contradiction)
  have o22 : observe (inst ⟨22, by decide⟩) s21 = event b 98 := by
    rfl
  rw [o22] at e22
  have p23 : s22.rip = address b (offset ⟨23, by decide⟩) := rfl
  have e23 := executesStep b integer s22 ⟨23, by decide⟩ img21 e.live p23 e.targetCanonical (by intro h; contradiction)
  have o23 : observe (inst ⟨23, by decide⟩) s22 = event b 100 := by
    rfl
  rw [o23] at e23
  have p24 : s23.rip = address b (offset ⟨24, by decide⟩) := rfl
  have e24 := executesStep b integer s23 ⟨24, by decide⟩ img21 e.live p24 e.targetCanonical (by intro _; rw [ret]; exact e.retCanonical)
  have o24 : observe (inst ⟨24, by decide⟩) s23 = readAt b 104 (address frame 48) 8 := by
    change Access.mk s23.rip (some ((s23.regs.rsp), 8)) none = _
    rw [sp23]
    rfl
  rw [o24] at e24
  refine ⟨(append e14 (append e15 (append e16 (append e17 (append e18 (append e19 (append e20 (append e21 (append e22 (append e23 e24)))))))))), e.live, ret, ?_, rfl, ?_⟩
  · change s23.regs.rsp+8 = _
    rw [sp23]
    exact address_add frame 48 8
  · change s21.mem = _
    rw [m21, m18, m17]

end Quic.DerSigPut.X86_64
