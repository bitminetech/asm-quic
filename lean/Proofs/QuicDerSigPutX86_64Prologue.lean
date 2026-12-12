import Proofs.QuicDerSigPutX86_64Call
import Proofs.QuicDerSigPutX86_64Steps

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address address_add address_nat address_zero event writeAt contains_address region)
open Quic.DerIntPut.X86_64 (ByteFrame)
open Quic.Put24.Contract (Load)

def startTrace (b frame : Address) : List Access :=
  [event b 0, writeAt b 4 (address frame 8) 8, writeAt b 8 (address frame 16) 8,
    writeAt b 13 (address frame 24) 8, event b 18, event b 22, writeAt b 27 frame 8]

def prologueState (base : Address) (s : Cpu) : Cpu :=
  scalar base (scalar base (scalar base (scalar base (scalar base
    (scalar base (scalar base s 0) 1) 2) 3) 4) 5) 6

structure Prologue (b integer frame : Address) (s t : Cpu) : Prop where
  run : Executes b integer (startTrace b frame) s t
  live : t.ms = none
  pc : t.rip = integer
  sp : t.regs.rsp = frame
  source : t.regs.rdi = s.regs.rdi
  destination : t.regs.rsi = address s.regs.rsi 2
  count : t.regs.rdx = address frame 32
  memory : t.mem =
    ((((s.mem.writeSize .q (address frame 8) s.regs.rdi).writeSize .q
      (address frame 16) s.regs.rsi).writeSize .q (address frame 24) s.regs.rdx).writeSize .q
      frame (address b 32))
  frameMemory : ByteFrame (region frame 48).Contains s.mem t.mem

theorem prologueSegment {os : OS} {l : Load os.profile} {g : Guest}
    (e : Loaded os l g) :
    Prologue l.actualEntry (nestedEntry l) ((key (os := os) l g).stackBase os.profile)
      g.cpu (prologueState l.actualEntry g.cpu) := by
  let s := g.cpu
  let b := l.actualEntry
  let integer := nestedEntry l
  let p := key (os := os) l g
  let frame := p.stackBase os.profile
  have frameEq : s.regs.rsp - 48 = frame := by cases os <;> rfl
  have target : b - 96 = integer := by cases os <;> rfl
  have codeLen : Quic.DerIntPut.X86_64.image.length = 95 := rfl
  have codeSize : Quic.DerIntPut.imageExtent os.profile = 95 := by cases os <;> rfl
  have canon : canonical (b-96) = true := by
    rw [target]
    have valid := e.geometry.codeValid.2.1
    rw [codeSize] at valid
    have start := contains_address valid (show 0 < 95 by decide)
    rw [Quic.DerIntPut.address_zero] at start
    exact (e.executable _ (.inr (by rwa [codeLen]))).2
  have valid : (region frame 48).Valid := by
    have stackValid : (region frame 56).Valid := by cases os <;> exact e.geometry.stackValid
    change frame.toNat + 56 ≤ 2^64 at stackValid
    change frame.toNat + 48 ≤ 2^64
    omega
  have codeSeparate : (p.stack os.profile).Disjoint (region b imageX86_64.length) :=
    e.geometry.privateWritable _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have codeOutside (i : Nat) (hi : i < imageX86_64.length) :
      ¬ (region frame 48).Contains (address b i) := by
    intro inside
    exact codeSeparate _ (by cases os <;> exact stackWritableInside inside)
      (contains_address e.geometry.codeValid.1 hi)
  have storeWord (m : Mem) (off : Nat) (bound : off + 8 ≤ 48) (word : Address) :
      ByteFrame (region frame 48).Contains m (m.writeSize .q (address frame off) word) := by
    apply ByteFrame.word
    intro i hi
    rw [address_add]
    exact contains_address valid (by omega)
  let s0 := scalar b s 0
  let s1 := scalar b s0 1
  let s2 := scalar b s1 2
  let s3 := scalar b s2 3
  let s4 := scalar b s3 4
  let s5 := scalar b s4 5
  let s6 := scalar b s5 6
  have spEq : s0.regs.rsp = frame + 8 := by
    change s.regs.rsp - 40 = frame + 8
    rw [← frameEq]
    bv_omega
  have m1 : s1.mem = s.mem.writeSize .q (address frame 8) s.regs.rdi := by
    change s.mem.writeSize .q s0.regs.rsp (s.regs.rdi &&& Size.q.mask) = _
    rw [spEq]
    have h : s.regs.rdi &&& Size.q.mask = s.regs.rdi := BitVec.and_allOnes
    rw [h]
    rfl
  have m2 : s2.mem = s1.mem.writeSize .q (address frame 16) s.regs.rsi := by
    change s1.mem.writeSize .q (s0.regs.rsp+8) (s.regs.rsi &&& Size.q.mask) = _
    rw [spEq]
    have h : s.regs.rsi &&& Size.q.mask = s.regs.rsi := BitVec.and_allOnes
    rw [h, show frame + 8 + 8 = address frame 16 by unfold address; bv_omega]
  have m3 : s3.mem = s2.mem.writeSize .q (address frame 24) s.regs.rdx := by
    change s2.mem.writeSize .q (s0.regs.rsp+16) (s.regs.rdx &&& Size.q.mask) = _
    rw [spEq]
    have h : s.regs.rdx &&& Size.q.mask = s.regs.rdx := BitVec.and_allOnes
    rw [h, show frame + 8 + 16 = address frame 24 by unfold address; bv_omega]
  have place : s5.regs.rsp - 8 = frame := by
    change s0.regs.rsp - 8 = _
    rw [spEq]
    bv_omega
  have m6 : s6.mem = s3.mem.writeSize .q frame (address b 32) := by
    change s3.mem.writeSize .q (s5.regs.rsp-8) (address b 32) = _
    rw [place]
  have w1 : ByteFrame (region frame 48).Contains s.mem s1.mem := by
    rw [m1]
    exact storeWord s.mem 8 (by decide) s.regs.rdi
  have w2 : ByteFrame (region frame 48).Contains s.mem s2.mem := by
    rw [m2]
    exact w1.trans (storeWord s1.mem 16 (by decide) s.regs.rsi)
  have w3 : ByteFrame (region frame 48).Contains s.mem s3.mem := by
    rw [m3]
    exact w2.trans (storeWord s2.mem 24 (by decide) s.regs.rdx)
  have w6 : ByteFrame (region frame 48).Contains s.mem s6.mem := by
    rw [m6]
    have h := storeWord s3.mem 0 (by decide) (address b 32)
    rw [address_zero] at h
    exact w3.trans h
  have p0 : s.rip = address b (offset ⟨0, by decide⟩) := by
    change s.rip = address b 0
    rw [address_zero]
    exact e.pc
  have e0 := executesStep b integer s ⟨0, by decide⟩ e.image e.live p0 canon (by intro h; contradiction)
  have o0 : observe (inst ⟨0, by decide⟩) s = event b 0 := by
    change Access.mk s.rip none none = _
    rw [e.pc]
    simp only [event, address_zero, b]
  rw [o0] at e0
  have p1 : s0.rip = address b (offset ⟨1, by decide⟩) := rfl
  have e1 := executesStep b integer s0 ⟨1, by decide⟩ e.image e.live p1 canon (by intro h; contradiction)
  have o1 : observe (inst ⟨1, by decide⟩) s0 = writeAt b 4 (address frame 8) 8 := by
    change observe ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdi), 4⟩ s0 = _
    simp only [observe, Quic.DerIntPut.X86_64.observe, Ea.addr, Ea.offset,
      Regs.get, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      Bool.false_eq_true, if_false, show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s0.rip none (some (s0.regs.rsp, 8)) = _
    rw [spEq]
    rfl
  rw [o1] at e1
  have p2 : s1.rip = address b (offset ⟨2, by decide⟩) := rfl
  have e2 := executesStep b integer s1 ⟨2, by decide⟩ (wrapperImageFrame e.image w1 codeOutside) e.live p2 canon (by intro h; contradiction)
  have o2 : observe (inst ⟨2, by decide⟩) s1 = writeAt b 8 (address frame 16) 8 := by
    change observe ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rsi), 5⟩ s1 = _
    simp only [observe, Quic.DerIntPut.X86_64.observe, Ea.addr, Ea.offset,
      Regs.get, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      Bool.false_eq_true, if_false, show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s1.rip none (some (s0.regs.rsp + 8, 8)) = _
    rw [spEq]
    have eq : frame + 8 + 8 = address frame 16 := by unfold address; bv_omega
    rw [eq]
    rfl
  rw [o2] at e2
  have p3 : s2.rip = address b (offset ⟨3, by decide⟩) := rfl
  have e3 := executesStep b integer s2 ⟨3, by decide⟩ (wrapperImageFrame e.image w2 codeOutside) e.live p3 canon (by intro h; contradiction)
  have o3 : observe (inst ⟨3, by decide⟩) s2 = writeAt b 13 (address frame 24) 8 := by
    change observe ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .rdx), 5⟩ s2 = _
    simp only [observe, Quic.DerIntPut.X86_64.observe, Ea.addr, Ea.offset,
      Regs.get, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
      Bool.false_eq_true, if_false, show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s2.rip none (some (s0.regs.rsp + 16, 8)) = _
    rw [spEq]
    have eq : frame + 8 + 16 = address frame 24 := by unfold address; bv_omega
    rw [eq]
    rfl
  rw [o3] at e3
  have p4 : s3.rip = address b (offset ⟨4, by decide⟩) := rfl
  have e4 := executesStep b integer s3 ⟨4, by decide⟩ (wrapperImageFrame e.image w3 codeOutside) e.live p4 canon (by intro h; contradiction)
  have o4 : observe (inst ⟨4, by decide⟩) s3 = event b 18 := by
    rfl
  rw [o4] at e4
  have p5 : s4.rip = address b (offset ⟨5, by decide⟩) := rfl
  have e5 := executesStep b integer s4 ⟨5, by decide⟩ (wrapperImageFrame e.image w3 codeOutside) e.live p5 canon (by intro h; contradiction)
  have o5 : observe (inst ⟨5, by decide⟩) s4 = event b 22 := by
    rfl
  rw [o5] at e5
  have p6 : s5.rip = address b (offset ⟨6, by decide⟩) := rfl
  have e6 := executesStep b integer s5 ⟨6, by decide⟩ (wrapperImageFrame e.image w3 codeOutside) e.live p6 canon (by intro h; contradiction)
  have o6 : observe (inst ⟨6, by decide⟩) s5 = writeAt b 27 frame 8 := by
    change Access.mk s5.rip none (some (s5.regs.rsp - 8, 8)) = _
    rw [place]
    rfl
  rw [o6] at e6
  have mem : s6.mem = ((((s.mem.writeSize .q (address frame 8) s.regs.rdi).writeSize .q
        (address frame 16) s.regs.rsi).writeSize .q (address frame 24) s.regs.rdx).writeSize .q
        frame (address b 32)) := by rw [m6, m3, m2, m1]
  have lengthArg : s6.regs.rdx = address frame 32 := by
    change s0.regs.rsp + 24 = _
    rw [spEq]
    unfold address
    bv_omega
  exact ⟨append e0 (append e1 (append e2 (append e3 (append e4 (append e5 e6))))),
    e.live, target, place, rfl, rfl, lengthArg, mem, w6⟩

end Quic.DerSigPut.X86_64
