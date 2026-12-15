import Proofs.QuicStreamResetLocalRISCV64State
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}

def prefixTrace (p : Buffers) : List Event :=
  [event p 0,event p 2 [(.write,slot p 8,8)],event p 4 [(.read,p.offset,8)],
   event p 6,event p 8 [(.read,p.error,8)]]

theorem start (e : Loaded l a) :
    let p := buffers a
    ∃ t, Steps l.actualEntry (prefixTrace p) a.initial t ∧
      At (a := a) l t 10 ∧ Control a t ∧ HasWord t 13 (streamPtr a) ∧
      HasWord t 14 (BitVec.ofNat 64 (errorCode a)) ∧
      ∀ i < p.extent, current a t i = original a i := by
  let p := buffers a
  let m := bytes a a.initial
  have mStart : bytes a a.initial = m := rfl
  have sp : HasWord a.initial 2 p.sp := e.sp
  have link : HasWord a.initial 1 p.ret := e.returning.trans (congrArg some e.ret.symm)
  have state : HasWord a.initial 10 p.state := e.arg0
  have arg : HasWord a.initial 11 p.offset := e.arg1
  have err : HasWord a.initial 12 p.error := e.arg2
  have pcStart : At (a := a) l a.initial 0 :=
    ⟨by simpa [address] using e.pc,CallFrame.start _ p.ret p.sp link sp⟩
  have oscope : canRead p p.offset 8 :=
    ⟨Or.inr rfl,e.geometry.aligned.2,Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩
  have escope : canRead p p.error 8 :=
    ⟨Or.inr rfl,e.geometry.errorAligned,Or.inr (Or.inr (Or.inl ⟨Nat.le_refl _,Nat.le_refl _⟩))⟩
  have ofit : p.offset.toNat+8 ≤ 2^64 := e.geometry.offsetValid
  have efit : p.error.toNat+8 ≤ 2^64 := e.geometry.errorValid
  obtain ⟨s0,run0,pc0,m0,w0_1,w0_2,w0_10,w0_11,w0_12⟩ :
      ∃ u, Steps l.actualEntry [event p 0] a.initial u ∧
        At (a := a) l u 2 ∧ bytes a u = m ∧
        HasWord u 1 (p.ret) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (p.offset) ∧
        HasWord u 12 (p.error) := by
    have step := one_addi (src := 2) (dst := 2) e pcStart (by decide) (by decide) (by decide) (p.sp) sp (-16) (by rfl)
    have obs : observe (address l.actualEntry 0) 0 a.initial = event p 0 := by
      unfold event
      rw [show p.entry = l.actualEntry from e.link.parent]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 0 a.initial 2 ((p.sp) + sign_extend (m := 64) (-16 : BitVec 12))) (t := a.initial) rfl).trans mStart
    have fresh := word_set (s := a.initial) (n := 2) (base := l.actualEntry) (off := 0) (by decide) ((p.sp) + sign_extend (m := 64) (-16 : BitVec 12))
    have eq : (p.sp) + sign_extend (m := 64) (-16 : BitVec 12) = frame p := by rw [frame,BitVec.sub_eq_add_neg]; rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps link (by decide) (by decide) (by decide),
      result,
      regStep_keeps state (by decide) (by decide) (by decide),
      regStep_keeps arg (by decide) (by decide) (by decide),
      regStep_keeps err (by decide) (by decide) (by decide)⟩
  obtain ⟨s2,run2,pc2,m2,w2_2,w2_10,w2_11,w2_12⟩ :
      ∃ u, Steps l.actualEntry [event p 2 [(.write,slot p 8,8)]] s0 u ∧
        At (a := a) l u 4 ∧ bytes a u = written (m) (slot p 8) (p.ret) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (p.offset) ∧
        HasWord u 12 (p.error) := by
    have step := one_store8 (base := 2) (src := 1) e pc0 (by decide) (by decide) (by decide) (frame p) (p.ret) (slot p 8) w0_2 w0_1
      8 (by rfl) (by rfl) (stackScope e 8 (by decide) (by decide)).2 (stackScope e 8 (by decide) (by decide)).2.2.1
    have obs : observe (address l.actualEntry 2) 2 s0 = event p 2 [(.write,slot p 8,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from e.link.parent]
      have word : s0.regs.get? .x2 = some (frame p) := w0_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := storeBytes e (stackFit e.geometry (d := 8) (by decide)).2.2 (stackScope e 8 (by decide) (by decide)).2 2 (p.ret) m0
    exact ⟨_,run,pc,mem,store_keeps w0_2 (by decide) (by decide),
      store_keeps w0_10 (by decide) (by decide),
      store_keeps w0_11 (by decide) (by decide),
      store_keeps w0_12 (by decide) (by decide)⟩
  obtain ⟨s4,run4,pc4,m4,w4_2,w4_10,w4_13,w4_11,w4_12⟩ :
      ∃ u, Steps l.actualEntry [event p 4 [(.read,p.offset,8)]] s2 u ∧
        At (a := a) l u 6 ∧ bytes a u = written (m) (slot p 8) (p.ret) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 13 (BitVec.ofNat 64 (origin a)) ∧
        HasWord u 11 (p.offset) ∧
        HasWord u 12 (p.error) := by
    have step := one_load8 (src := 11) (dst := 13) e pc2 (by decide) (by decide) (by decide) (p.offset) w2_11 0 (by rfl)
      (p.offset) (by exact BitVec.add_zero _) oscope
    have obs : observe (address l.actualEntry 4) 4 s2 = event p 4 [(.read,p.offset,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from e.link.parent]
      have word : s2.regs.get? .x11 = some (p.offset) := w2_11
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 4 s2 13 (mappedBytes (mapping a s2) (p.offset) 8)) (t := s2) rfl).trans m2
    have fresh := word_set (s := s2) (n := 13) (base := l.actualEntry) (off := 4) (by decide) (mappedBytes (mapping a s2) (p.offset) 8)
    have eq : mappedBytes (mapping a s2) (p.offset) 8 = BitVec.ofNat 64 (origin a) := by
      rw [mappedWord ofit m2]
      have apart : p.offset.toNat+8 ≤ (slot p 8).toNat ∨ (slot p 8).toNat+8 ≤ p.offset.toNat := by
        have g : Geometry .linuxRV p := e.geometry
        have sep := g.offsetApart (p.stackRead .linuxRV) (by simp)
        have inSlot := (stackFit g (d := 8) (by decide)).1
        apply Classical.byContradiction
        intro bad
        by_cases lo : p.offset.toNat ≤ (slot p 8).toNat
        · exact sep (slot p 8) ⟨lo, by change _ < p.offset.toNat+8; omega⟩
            ⟨inSlot.1, by have h := inSlot.2; omega⟩
        · exact sep p.offset ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide : 0 < 8)⟩
            ⟨by have h := inSlot.1; omega, by have h := inSlot.2; omega⟩
      exact wordPreserved _ _ _ _ apart.symm
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w2_2 (by decide) (by decide) (by decide),
      regStep_keeps w2_10 (by decide) (by decide) (by decide),
      result,
      regStep_keeps w2_11 (by decide) (by decide) (by decide),
      regStep_keeps w2_12 (by decide) (by decide) (by decide)⟩
  obtain ⟨s6,run6,pc6,m6,w6_2,w6_10,w6_13,w6_11,w6_12⟩ :
      ∃ u, Steps l.actualEntry [event p 6] s4 u ∧
        At (a := a) l u 8 ∧ bytes a u = written (m) (slot p 8) (p.ret) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 13 (ptr p (origin a)) ∧
        HasWord u 11 (p.offset) ∧
        HasWord u 12 (p.error) := by
    have step := one_add (lhs := 13) (rhs := 10) (dst := 13) e pc4 (by decide) (by decide) (by decide) (by decide) (BitVec.ofNat 64 (origin a)) (p.state) w4_13 w4_10 (by rfl)
    have obs : observe (address l.actualEntry 6) 6 s4 = event p 6 := by
      unfold event
      rw [show p.entry = l.actualEntry from e.link.parent]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 6 s4 13 ((BitVec.ofNat 64 (origin a)) + (p.state))) (t := s4) rfl).trans m4
    have fresh := word_set (s := s4) (n := 13) (base := l.actualEntry) (off := 6) (by decide) ((BitVec.ofNat 64 (origin a)) + (p.state))
    have eq : (BitVec.ofNat 64 (origin a)) + (p.state) = ptr p (origin a) := by exact BitVec.add_comm _ _
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w4_2 (by decide) (by decide) (by decide),
      regStep_keeps w4_10 (by decide) (by decide) (by decide),
      result,
      regStep_keeps w4_11 (by decide) (by decide) (by decide),
      regStep_keeps w4_12 (by decide) (by decide) (by decide)⟩
  obtain ⟨s8,run8,pc8,m8,w8_2,w8_10,w8_14,w8_11,w8_13⟩ :
      ∃ u, Steps l.actualEntry [event p 8 [(.read,p.error,8)]] s6 u ∧
        At (a := a) l u 10 ∧ bytes a u = written (m) (slot p 8) (p.ret) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 14 (BitVec.ofNat 64 (errorCode a)) ∧
        HasWord u 11 (p.offset) ∧
        HasWord u 13 (streamPtr a) := by
    have step := one_load8 (src := 12) (dst := 14) e pc6 (by decide) (by decide) (by decide) (p.error) w6_12 0 (by rfl)
      (p.error) (by exact BitVec.add_zero _) escope
    have obs : observe (address l.actualEntry 8) 8 s6 = event p 8 [(.read,p.error,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from e.link.parent]
      have word : s6.regs.get? .x12 = some (p.error) := w6_12
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 8 s6 14 (mappedBytes (mapping a s6) (p.error) 8)) (t := s6) rfl).trans m6
    have fresh := word_set (s := s6) (n := 14) (base := l.actualEntry) (off := 8) (by decide) (mappedBytes (mapping a s6) (p.error) 8)
    have eq : mappedBytes (mapping a s6) (p.error) 8 = BitVec.ofNat 64 (errorCode a) := by
      rw [mappedWord efit m6]
      have apart : p.error.toNat+8 ≤ (slot p 8).toNat ∨ (slot p 8).toNat+8 ≤ p.error.toNat := by
        have g : Geometry .linuxRV p := e.geometry
        have sep := g.errorApart (p.stackRead .linuxRV) (by simp)
        have inSlot := (stackFit g (d := 8) (by decide)).1
        apply Classical.byContradiction
        intro bad
        by_cases lo : p.error.toNat ≤ (slot p 8).toNat
        · exact sep (slot p 8) ⟨lo, by change _ < p.error.toNat+8; omega⟩
            ⟨inSlot.1, by have h := inSlot.2; omega⟩
        · exact sep p.error ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide : 0 < 8)⟩
            ⟨by have h := inSlot.1; omega, by have h := inSlot.2; omega⟩
      exact wordPreserved _ _ _ _ apart.symm
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w6_2 (by decide) (by decide) (by decide),
      regStep_keeps w6_10 (by decide) (by decide) (by decide),
      result,
      regStep_keeps w6_11 (by decide) (by decide) (by decide),
      regStep_keeps w6_13 (by decide) (by decide) (by decide)⟩
  have writes : MemoryFrame p.stackWrite.Contains m (bytes a s8) := by
    rw [m8]
    exact MemoryFrame.store _ _ _ (e.geometry.stackInside (d := 8) (by decide))
  refine ⟨s8,steps_append run0 (steps_append run2 (steps_append run4 (steps_append run6 run8))),
    pc8,⟨w8_2,w8_10,w8_11,?_,writes.weaken fun _ hit => Or.inr hit⟩,w8_13,w8_14,writes.state e.geometry⟩
  rw [m8]; exact wordWritten _ _ _

end Quic.StreamResetLocal.RISCV64
