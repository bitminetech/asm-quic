import Proofs.QuicStreamAdvanceRISCV64Geometry

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


def Scratch (s : RAMMachine) : Prop :=
  ∀ r ∈ [.x12, .x13, .x14, .x15, .x16, .x17], (s.regs.get? r).isSome

theorem Scratch.putReg (h : Scratch s) (r : Register) (v : RegisterType r) :
    Scratch (put s r v) := by
  intro q member
  by_cases test : q = r
  · subst q
    rw [read_put];rfl
  · rw [read_put_other _ _ _ _ test]
    exact h q member

theorem Scratch.regStep {base : Address} {off n : Nat} {v : Address} (h : Scratch s) :
    Scratch (regStep base off s n v) :=
  ((h.putReg _ _).putReg _ _).putReg _ _

theorem Scratch.storeStep {base dest : Address} {off w : Nat} {v : BitVec (8*w)} (h : Scratch s) :
    Scratch (storeStep base off s dest w v) := by
  unfold Quic.StreamAdvance.RISCV64.storeStep
  apply Scratch.putReg
  intro q member
  rw [patch_regs]
  exact h.putReg .nextPC _ q member

theorem Scratch.jumpStep {base dest : Address} {off : Nat} (h : Scratch s) :
    Scratch (jumpStep base off s dest) := ((h.putReg _ _).putReg _ _).putReg _ _

theorem Scratch.skipStep {base : Address} {off : Nat} (h : Scratch s) :
    Scratch (skipStep base off s) := (h.putReg _ _).putReg _ _

theorem HasWord.revalue {n : Nat} {v w : Address} (h : HasWord s n v)
    (eq : v = w) : HasWord s n w := eq ▸ h

def startTrace (p : Buffers) : List Event :=
  [event p 0,event p 2 [(.write,slot p 40,8)],event p 4 [(.read,p.offset,8)],
   event p 8,event p 10 [(.write,slot p 0,8)],event p 12 [(.write,slot p 8,8)]]

theorem prologue (e : Loaded l a) (rStart : Scratch a.initial) :
    ∃ u, Tracked l.actualEntry a.callee.actualEntry (startTrace (buffers a)) a.initial u ∧
      At (a := a) l u 14 ∧ Control a u ∧ Scratch u ∧
      ∀ i < a.extent, stateBytes (bytes a u) (buffers a) i =
        stateBytes (bytes a a.initial) (buffers a) i := by
  let p := buffers a
  let m := bytes a a.initial
  have mStart : bytes a a.initial = m := rfl
  have sp : HasWord a.initial 2 p.sp := mapReg _ .x2 (e.registers _ (by simp))
  have link : HasWord a.initial 1 p.ret := mapReg _ .x1 (by rw [e.returning]; rfl)
  have state : HasWord a.initial 10 p.state := mapReg _ .x10 (e.registers _ (by simp))
  have arg : HasWord a.initial 11 p.offset := mapReg _ .x11 (e.registers _ (by simp))
  have pcStart : At (a := a) l a.initial 0 :=
    ⟨by simpa [address] using e.pc,CallFrame.start _ p.ret p.sp link sp⟩
  have oscope : canRead p p.offset 8 :=
    ⟨Or.inr (Or.inr rfl),e.geometry.aligned.2,Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩
  have ofit : p.offset.toNat+8 ≤ 2^64 := e.geometry.offsetValid
  obtain ⟨s0,run0,pc0,m0,r0,w0_1,w0_2,w0_10,w0_11⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 0] a.initial u ∧
        At (a := a) l u 2 ∧ bytes a u = m ∧ Scratch u ∧
        HasWord u 1 (p.ret) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (p.offset) := by
    have step := one_addi (src := 2) (dst := 2) e pcStart (by decide) (by decide) (by decide) (p.sp) sp (-48) (by rfl)
    have obs : observe (address l.actualEntry 0) 0 a.initial = event p 0 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 0 a.initial 2 ((p.sp) + sign_extend (m := 64) (-48 : BitVec 12))) (t := a.initial) rfl).trans mStart
    have fresh := word_set (s := a.initial) (n := 2) (base := l.actualEntry) (off := 0) (by decide) ((p.sp) + sign_extend (m := 64) (-48 : BitVec 12))
    have eq : (p.sp) + sign_extend (m := 64) (-48 : BitVec 12) = frame p := by rw [frame,BitVec.sub_eq_add_neg]; rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,rStart.regStep,regStep_keeps link (by decide) (by decide) (by decide),
      result,
      regStep_keeps state (by decide) (by decide) (by decide),
      regStep_keeps arg (by decide) (by decide) (by decide)⟩
  obtain ⟨s2,run2,pc2,m2,r2,w2_2,w2_10,w2_11⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 2 [(.write,slot p 40,8)]] s0 u ∧
        At (a := a) l u 4 ∧ bytes a u = written (m) (slot p 40) (p.ret) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (p.offset) := by
    have step := one_store8 (base := 2) (src := 1) e pc0 (by decide) (by decide) (by decide) (frame p) (p.ret) (slot p 40) w0_2 w0_1
      40 (by rfl) (by rfl) (stackScope e 40 (by decide) (by decide)).2 (stackScope e 40 (by decide) (by decide)).2.2.1
    have obs : observe (address l.actualEntry 2) 2 s0 = event p 2 [(.write,slot p 40,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s0.regs.get? .x2 = some (frame p) := w0_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := storeBytes e (stackFit e.geometry (d := 40) (by decide)).2.2 (stackScope e 40 (by decide) (by decide)).2 2 (p.ret) m0
    exact ⟨_,run,pc,mem,r0.storeStep,store_keeps w0_2 (by decide) (by decide),
      store_keeps w0_10 (by decide) (by decide),
      store_keeps w0_11 (by decide) (by decide)⟩
  obtain ⟨s4,run4,pc4,m4,r4,w4_2,w4_10,w4_5⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 4 [(.read,p.offset,8)]] s2 u ∧
        At (a := a) l u 8 ∧ bytes a u = written (m) (slot p 40) (p.ret) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 5 (BitVec.ofNat 64 (streamOf a)) := by
    have step := one_load8 (src := 11) (dst := 5) e pc2 (by decide) (by decide) (by decide) (p.offset) w2_11 0 (by rfl)
      (p.offset) (by exact BitVec.add_zero _) oscope
    have obs : observe (address l.actualEntry 4) 4 s2 = event p 4 [(.read,p.offset,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s2.regs.get? .x11 = some (p.offset) := w2_11
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 4 s2 5 (mappedBytes (mapping a s2) (p.offset) 8)) (t := s2) rfl).trans m2
    have fresh := word_set (s := s2) (n := 5) (base := l.actualEntry) (off := 4) (by decide) (mappedBytes (mapping a s2) (p.offset) 8)
    have eq : mappedBytes (mapping a s2) (p.offset) 8 = BitVec.ofNat 64 (streamOf a) := by
      rw [mappedWord ofit m2]
      have apart : p.offset.toNat+8 ≤ (slot p 40).toNat ∨ (slot p 40).toNat+8 ≤ p.offset.toNat := by
        have g : Geometry .linuxRV p := e.geometry
        have sep := g.offsetApart (p.stackRead .linuxRV) (by simp)
        have inSlot := (stackFit g (d := 40) (by decide)).1
        apply Classical.byContradiction
        intro bad
        by_cases lo : p.offset.toNat ≤ (slot p 40).toNat
        · exact sep (slot p 40) ⟨lo, by change _ < p.offset.toNat+8; omega⟩
            ⟨inSlot.1, by have h := inSlot.2; omega⟩
        · exact sep p.offset ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide : 0 < 8)⟩
            ⟨by have h := inSlot.1; omega, by have h := inSlot.2; omega⟩
      exact wordPreserved _ _ _ _ apart.symm
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,r2.regStep,regStep_keeps w2_2 (by decide) (by decide) (by decide),
      regStep_keeps w2_10 (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s8,run8,pc8,m8,r8,w8_2,w8_10,w8_5⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 8] s4 u ∧
        At (a := a) l u 10 ∧ bytes a u = written (m) (slot p 40) (p.ret) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 5 (ptr p (streamOf a)) := by
    have step := one_add (lhs := 5) (rhs := 10) (dst := 5) e pc4 (by decide) (by decide) (by decide) (by decide) (BitVec.ofNat 64 (streamOf a)) (p.state) w4_5 w4_10 (by rfl)
    have obs : observe (address l.actualEntry 8) 8 s4 = event p 8 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 8 s4 5 ((BitVec.ofNat 64 (streamOf a)) + (p.state))) (t := s4) rfl).trans m4
    have fresh := word_set (s := s4) (n := 5) (base := l.actualEntry) (off := 8) (by decide) ((BitVec.ofNat 64 (streamOf a)) + (p.state))
    have eq : (BitVec.ofNat 64 (streamOf a)) + (p.state) = ptr p (streamOf a) := by exact BitVec.add_comm _ _
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,r4.regStep,regStep_keeps w4_2 (by decide) (by decide) (by decide),
      regStep_keeps w4_10 (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s10,run10,pc10,m10,r10,w10_2,w10_5⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 10 [(.write,slot p 0,8)]] s8 u ∧
        At (a := a) l u 12 ∧ bytes a u = written (written (m) (slot p 40) (p.ret)) (slot p 0) (p.state) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) := by
    have step := one_store8 (base := 2) (src := 10) e pc8 (by decide) (by decide) (by decide) (frame p) (p.state) (slot p 0) w8_2 w8_10
      0 (by rfl) (by rfl) (stackScope e 0 (by decide) (by decide)).2 (stackScope e 0 (by decide) (by decide)).2.2.1
    have obs : observe (address l.actualEntry 10) 10 s8 = event p 10 [(.write,slot p 0,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s8.regs.get? .x2 = some (frame p) := w8_2
      simp only [observe,reg,word,Option.getD_some]
      simp [slot]
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := storeBytes e (stackFit e.geometry (d := 0) (by decide)).2.2 (stackScope e 0 (by decide) (by decide)).2 10 (p.state) m8
    exact ⟨_,run,pc,mem,r8.storeStep,store_keeps w8_2 (by decide) (by decide),
      store_keeps w8_5 (by decide) (by decide)⟩
  obtain ⟨s12,run12,pc12,m12,r12,w12_2⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 12 [(.write,slot p 8,8)]] s10 u ∧
        At (a := a) l u 14 ∧ bytes a u = written (written (written (m) (slot p 40) (p.ret)) (slot p 0) (p.state)) (slot p 8) (ptr p (streamOf a)) ∧ Scratch u ∧
        HasWord u 2 (frame p) := by
    have step := one_store8 (base := 2) (src := 5) e pc10 (by decide) (by decide) (by decide) (frame p) (ptr p (streamOf a)) (slot p 8) w10_2 w10_5
      8 (by rfl) (by rfl) (stackScope e 8 (by decide) (by decide)).2 (stackScope e 8 (by decide) (by decide)).2.2.1
    have obs : observe (address l.actualEntry 12) 12 s10 = event p 12 [(.write,slot p 8,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s10.regs.get? .x2 = some (frame p) := w10_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := storeBytes e (stackFit e.geometry (d := 8) (by decide)).2.2 (stackScope e 8 (by decide) (by decide)).2 12 (ptr p (streamOf a)) m10
    exact ⟨_,run,pc,mem,r10.storeStep,store_keeps w10_2 (by decide) (by decide)⟩

  have g := e.geometry
  have onStack : MemoryFrame (p.stackWrite .linuxRV).Contains m (bytes a s12) := by
    rw [m12]
    exact (MemoryFrame.store m _ _ (r := p.stackWrite .linuxRV)
      (stackFit g (d := 40) (by decide)).1).trans
      ((MemoryFrame.store _ _ _ (r := p.stackWrite .linuxRV)
        (stackFit g (d := 0) (by decide)).1).trans
        (MemoryFrame.store _ _ _ (r := p.stackWrite .linuxRV)
          (stackFit g (d := 8) (by decide)).1))
  refine ⟨s12,steps_append run0 (steps_append run2 (steps_append run4 (steps_append run8 (steps_append run10 (run12))))),pc12,
    ⟨pc12.frame,w12_2,onStack.weaken (fun _ h => .inr h),?_⟩,r12,onStack.state g⟩
  rw [m12]
  constructor
  · rw [slotKeep g _ 8 0 (by decide) (by decide) (by decide),wordWritten]
  · exact wordWritten _ _ _
  · rw [slotKeep g _ 8 40 (by decide) (by decide) (by decide),
      slotKeep g _ 0 40 (by decide) (by decide) (by decide),wordWritten]

end Quic.StreamAdvance.RISCV64
