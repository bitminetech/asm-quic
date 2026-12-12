import Proofs.QuicDerSigPutARM64Memory
import Proofs.QuicDerSigPutARM64Steps

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace Quic.DerSigPut.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address address_add address_nat contains_address region event writeAt)

def startTrace (p : Public) : List Access :=
  let b := p.entry
  let a := p.stackBase .linuxArm
  [writeAt b 0 a 16, event b 4, writeAt b 8 (address a 16) 16,
    writeAt b 12 (address a 32) 8, event b 16, event b 20, event b 24]

def prologueState (s : State) : State :=
  scalar (scalar (scalar (scalar (scalar (scalar (scalar s 0) 1) 2) 3) 4) 5) 6

theorem stackPrologue {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (entry : Loaded os l s) :
    let p := key (os := os) l s
    let t := prologueState s
    Executes l.actualEntry (nestedEntry l) (startTrace p) s t ∧
    t.status = .Running ∧ t.pc = nestedEntry l ∧
    t.sp = p.stackBase os.profile ∧ t.readReg64 .lr = address l.actualEntry 28 ∧
    t.readReg64 .x0 = p.src ∧ t.readReg64 .x1 = address p.dst 2 ∧
    t.readReg64 .x2 = address (p.stackBase os.profile) 40 ∧
    MemFrame (p.stackWritable os.profile).Contains s.mem t.mem := by
  let b := l.actualEntry
  let integer := nestedEntry l
  let p := key (os := os) l s
  let frame := p.stackBase os.profile
  let s0 := scalar s 0
  let s1 := scalar s0 1
  let s2 := scalar s1 2
  let s3 := scalar s2 3
  let s4 := scalar s3 4
  let s5 := scalar s4 5
  let s6 := scalar s5 6
  have f : frame = s.sp - 64 := by cases os <;> rfl
  have stackValid : (p.stackWritable os.profile).Valid := by
    cases os <;> exact entry.geometry.stackValid
  have codeSeparate : (p.stack os.profile).Disjoint (region p.entry imageARM64.length) :=
    entry.geometry.privateWritable _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
      _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  have codeOutside (i : Nat) (hi : i < imageARM64.length) :
      ¬ (p.stackWritable os.profile).Contains (address b i) := by
    intro inside
    exact codeSeparate _ (stackWritableInside inside)
      (contains_address entry.geometry.codeValid.1 hi)
  have stall (off : Nat) (bound : off + 8 ≤ 64) (m : Memory) (v : Address) :
      MemFrame (p.stackWritable os.profile).Contains m (m.write64 (address frame off) v) := by
    apply MemFrame.word
    intro i hi
    rw [address_add]
    have len : stackBytes os.profile = 64 := by cases os <;> rfl
    exact contains_address stackValid (by omega)
  have m0 : MemFrame (p.stackWritable os.profile).Contains s.mem s0.mem := by
    change MemFrame _ s.mem ((s.mem.write64 (s.sp - 64) (s.readReg64 (.gpr 29))).write64
      (s.sp - 64 + 8) (s.readReg64 .lr))
    rw [← f]
    have first : MemFrame (p.stackWritable os.profile).Contains s.mem
        (s.mem.write64 frame (s.readReg64 (.gpr 29))) := by
      have h := stall 0 (by decide) s.mem (s.readReg64 (.gpr 29))
      rw [Quic.DerIntPut.address_zero] at h
      exact h
    have second := stall 8 (by decide) (s.mem.write64 frame (s.readReg64 (.gpr 29))) (s.readReg64 .lr)
    exact first.trans second
  have m2 : MemFrame (p.stackWritable os.profile).Contains s.mem s2.mem := by
    change MemFrame _ s.mem ((s0.mem.write64 (s0.sp + 16) (s.readReg64 .x0)).write64
      (s0.sp + 16 + 8) (s.readReg64 .x1))
    have sp0 : s0.sp = frame := f.symm
    rw [sp0]
    rw [show frame + 16 + 8 = address frame 24 by unfold address; bv_omega]
    exact m0.trans ((stall 16 (by decide) s0.mem (s.readReg64 .x0)).trans
      (stall 24 (by decide) (s0.mem.write64 (address frame 16) (s.readReg64 .x0))
        (s.readReg64 .x1)))
  have m3 : MemFrame (p.stackWritable os.profile).Contains s.mem s3.mem := by
    change MemFrame _ s.mem (s2.mem.write64 (s.sp - 64 + 32) (s.readReg64 .x2))
    rw [← f]
    exact m2.trans (stall 32 (by decide) s2.mem (s.readReg64 .x2))
  have spAlignedOf (u : State) (h : u.sp.toNat % 16 = 0) : u.spAligned = true := by
    have mask : u.sp &&& 15#64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      change u.sp.toNat &&& (2 ^ 4 - 1) = 0
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact h
    simp [State.spAligned, mask]
  have aligned : s.spAligned = true := spAlignedOf s entry.stackAligned
  have alignedFrame : s0.spAligned = true := by
    apply spAlignedOf
    rw [show s0.sp = frame from f.symm, stackBaseNat entry.geometry]
    have bytes : stackBytes os.profile = 64 := by cases os <;> rfl
    rw [bytes]
    change (p.sp.toNat - 64) % 16 = 0
    have liveStack : 64 ≤ p.sp.toNat := by
      have h := entry.geometry.stackNonWrapping
      rwa [bytes] at h
    have al : p.sp.toNat % 16 = 0 := entry.stackAligned
    omega
  have wr (i : Nat) (hi : i < 8) : s.mem.canWrite (address frame (8 * i)) 8 = true :=
    entry.stackWordWrite i hi
  have grant0 : Grant s 0 := by
    change s.spAligned = true ∧ s.mem.canWrite (s.sp - 64) 8 = true ∧
      s.mem.canWrite (s.sp - 64 + 8) 8 = true
    rw [← f]
    have atFrame : s.mem.canWrite frame 8 = true := by
      simpa only [Nat.mul_zero, Quic.DerIntPut.address_zero] using wr 0 (by decide)
    exact ⟨aligned, atFrame, wr 1 (by decide)⟩
  have grant2 : Grant s1 2 := by
    change s0.spAligned = true ∧ s0.mem.canWrite (s0.sp + 16) 8 = true ∧
      s0.mem.canWrite (s0.sp + 16 + 8) 8 = true
    have sp0 : s0.sp = frame := f.symm
    simpa only [sp0, Memory.canWrite, Memory.allPerm, m0.perm,
      show frame + 16 + 8 = address frame 24 by unfold address; bv_omega] using
      And.intro alignedFrame (And.intro (wr 2 (by decide)) (wr 3 (by decide)))
  have grant3 : Grant s2 3 := by
    change s0.spAligned = true ∧ s2.mem.canWrite (s0.sp + 32) 8 = true
    have sp0 : s0.sp = frame := f.symm
    simpa only [sp0, Memory.canWrite, Memory.allPerm, m2.perm] using
      And.intro alignedFrame (wr 4 (by decide))
  have atStage (i : Nat) :
      address b (4 * i) + 4#64 = address b (4 * (i+1)) :=
    Quic.DerIntPut.ARM64.pcAdvance b i
  have pc0 : s0.pc = address b 4 := by
    change s.pc + 4#64 = address b 4
    rw [entry.pc]
    rfl
  have pc1 : s1.pc = address b 8 := by simp only [s1, scalar, State.advancePC, State.writeReg64]; rw [pc0]; exact atStage 1
  have pc2 : s2.pc = address b 12 := by simp only [s2, scalar, State.advancePC, State.setMem]; rw [pc1]; exact atStage 2
  have pc3 : s3.pc = address b 16 := by simp only [s3, scalar, State.advancePC, State.setMem]; rw [pc2]; exact atStage 3
  have pc4 : s4.pc = address b 20 := by simp only [s4, scalar, State.advancePC, State.writeReg64]; rw [pc3]; exact atStage 4
  have pc5 : s5.pc = address b 24 := by simp only [s5, scalar, State.advancePC, State.writeReg64]; rw [pc4]; exact atStage 5
  have e0 := executesStep b integer s ⟨0, by decide⟩ entry.image entry.live
    (by simpa [b, address] using entry.pc) grant0
  have e1 := executesStep b integer s0 ⟨1, by decide⟩ (m0.image entry.image codeOutside) entry.live pc0 trivial
  have e2 := executesStep b integer s1 ⟨2, by decide⟩ (m0.image entry.image codeOutside) entry.live pc1 grant2
  have e3 := executesStep b integer s2 ⟨3, by decide⟩ (m2.image entry.image codeOutside) entry.live pc2 grant3
  have e4 := executesStep b integer s3 ⟨4, by decide⟩ (m3.image entry.image codeOutside) entry.live pc3 trivial
  have e5 := executesStep b integer s4 ⟨5, by decide⟩ (m3.image entry.image codeOutside) entry.live pc4 trivial
  have e6 := executesStep b integer s5 ⟨6, by decide⟩ (m3.image entry.image codeOutside) entry.live pc5 trivial
  have p6 : s6.pc = integer := by
    change s5.pc - 152 = integer
    rw [pc5]
    have delta : integerDistance os.profile = 128 := by cases os <;> rfl
    simp only [integer, nestedEntry, delta, address, b]
    bv_omega
  have lr : s6.readReg64 .lr = address b 28 := by
    change s5.pc + 4 = address b 28
    rw [pc5]
    exact atStage 6
  refine ⟨?_, entry.live, p6, f.symm, lr, rfl, rfl, ?_, m3⟩
  · have read0 : observe (instr ⟨0, by decide⟩) s = writeAt b 0 frame 16 := by
      simp only [instr, instructions, List.getElem_cons_zero, observe, evalAddrMode,
        writeAt, event, Quic.DerIntPut.address_zero]
      have atStack : s.readReg64 .sp + (-64 : Address) = frame := by
        rw [f]
        change s.sp + (-64 : Address) = s.sp - 64
        bv_omega
      rw [atStack, entry.pc]
    have read1 : observe (instr ⟨1, by decide⟩) s0 = event b 4 := by
      change Access.mk s0.pc none none = _
      rw [pc0]
      rfl
    have read2 : observe (instr ⟨2, by decide⟩) s1 = writeAt b 8 (address frame 16) 16 := by
      change Access.mk s1.pc none (some (s0.sp + 16, 16)) = _
      rw [pc1, show s0.sp = frame from f.symm]
      rfl
    have read3 : observe (instr ⟨3, by decide⟩) s2 = writeAt b 12 (address frame 32) 8 := by
      change Access.mk s2.pc none (some (s0.sp + 32, 8)) = _
      rw [pc2, show s0.sp = frame from f.symm]
      rfl
    have read4 : observe (instr ⟨4, by decide⟩) s3 = event b 16 := by
      change Access.mk s3.pc none none = _
      rw [pc3]
      rfl
    have read5 : observe (instr ⟨5, by decide⟩) s4 = event b 20 := by
      change Access.mk s4.pc none none = _
      rw [pc4]
      rfl
    have read6 : observe (instr ⟨6, by decide⟩) s5 = event b 24 := by
      change Access.mk s5.pc none none = _
      rw [pc5]
      rfl
    rw [read0] at e0
    rw [read1] at e1
    rw [read2] at e2
    rw [read3] at e3
    rw [read4] at e4
    rw [read5] at e5
    rw [read6] at e6
    have sameFrame : p.stackBase .linuxArm = frame := by cases os <;> rfl
    change Executes b integer (startTrace p) s s6
    unfold startTrace
    rw [sameFrame]
    exact append e0 (append e1 (append e2 (append e3 (append e4 (append e5 e6)))))
  · change s.sp - 64 + 40 = address frame 40
    rw [f]
    rfl

structure SavedStack (frame : Address) (src dst written : Address)
    (s : State) (m : Memory) : Prop where
  fp : m.read64 frame = s.readReg64 (.gpr 29)
  lr : m.read64 (address frame 8) = s.readReg64 .lr
  source : m.read64 (address frame 16) = src
  destination : m.read64 (address frame 24) = dst
  count : m.read64 (address frame 32) = written

private theorem keepWord (m : Memory) (frame value : Address) (read write : Nat)
    (separate : read + 8 ≤ write ∨ write + 8 ≤ read)
    (rbound : read + 8 ≤ 64) (wbound : write + 8 ≤ 64)
    (valid : (region frame 64).Valid) :
    (m.write64 (address frame write) value).read64 (address frame read) =
      m.read64 (address frame read) := by
  have frameWrite := MemFrame.word (allowed := fun a => ∃ i < 8, a = address (address frame write) i)
    m (address frame write) value (fun i hi => ⟨i, hi, rfl⟩)
  apply frameWrite.readWord
  intro i hi ⟨j, hj, eq⟩
  simp only [address_add] at eq
  have left := address_nat valid (show read + i < 64 by omega)
  have right := address_nat valid (show write + j < 64 by omega)
  rw [eq, right] at left
  omega

theorem savedPrologue {os : OS} {l : Quic.Put24.Contract.Load os.profile} {s : State}
    (entry : Loaded os l s) :
    let p := key (os := os) l s
    SavedStack (p.stackBase os.profile) p.src p.dst p.written s (prologueState s).mem := by
  dsimp only
  let p := key (os := os) l s
  let frame := p.stackBase os.profile
  have valid : (region frame 64).Valid := by cases os <;> exact entry.geometry.stackValid
  let f := s.readReg64 (.gpr 29)
  let r := s.readReg64 .lr
  let x := s.readReg64 .x0
  let y := s.readReg64 .x1
  let z := s.readReg64 .x2
  let m0 := s.mem.write64 (address frame 0) f
  let m1 := m0.write64 (address frame 8) r
  let m2 := m1.write64 (address frame 16) x
  let m3 := m2.write64 (address frame 24) y
  let m4 := m3.write64 (address frame 32) z
  have mEq : (prologueState s).mem = m4 := by
    change (((((s.mem.write64 (s.sp - 64) f).write64 (s.sp - 64 + 8) r).write64
      (s.sp - 64 + 16) x).write64 (s.sp - 64 + 16 + 8) y).write64 (s.sp - 64 + 32) z) = m4
    have fEq : s.sp - 64 = frame := by cases os <;> rfl
    rw [fEq]
    have eq24 : frame + 16 + 8 = address frame 24 := by unfold address; bv_omega
    rw [eq24]
    dsimp only [m4, m3, m2, m1, m0]
    rw [Quic.DerIntPut.address_zero]
    rfl
  have word (m : Memory) (off : Nat) (v : Address) :
      (m.write64 (address frame off) v).read64 (address frame off) = v :=
    Quic.DerIntPut.ARM64.readWordWrite m _ v
  have keep (m : Memory) (v : Address) (i j : Nat)
      (order : i + 8 ≤ j) (jcap : j + 8 ≤ 64) :
      (m.write64 (address frame j) v).read64 (address frame i) = m.read64 (address frame i) :=
    keepWord m frame v i j (.inl order) (by omega) jcap valid
  rw [mEq]
  constructor
  · change m4.read64 frame = f
    rw [← Quic.DerIntPut.address_zero frame]
    exact (keep m3 z 0 32 (by decide) (by decide)).trans
      ((keep m2 y 0 24 (by decide) (by decide)).trans
        ((keep m1 x 0 16 (by decide) (by decide)).trans
          ((keep m0 r 0 8 (by decide) (by decide)).trans (word s.mem 0 f))))
  · exact (keep m3 z 8 32 (by decide) (by decide)).trans
      ((keep m2 y 8 24 (by decide) (by decide)).trans
        ((keep m1 x 8 16 (by decide) (by decide)).trans (word m0 8 r)))
  · exact (keep m3 z 16 32 (by decide) (by decide)).trans
      ((keep m2 y 16 24 (by decide) (by decide)).trans (word m1 16 x))
  · exact (keep m3 z 24 32 (by decide) (by decide)).trans (word m2 24 y)
  · exact word m3 32 z

end Quic.DerSigPut.ARM64
