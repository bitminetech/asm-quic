import Proofs.QuicStreamAckedRISCV64Input
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def fieldTrace (p : Buffers) : List Event :=
  [event p 22,
   event p 24 [(.read,p.request + BitVec.ofNat 64 0,8)],
   event p 26 [(.write,slot p 104,8)],
   event p 28,
   event p 32 [(.read,p.request + BitVec.ofNat 64 8,8)],
   event p 36 [(.read,p.request + BitVec.ofNat 64 16,8)],
   event p 40,
   event p 42 [(.read,p.request + BitVec.ofNat 64 24,8)]]

theorem field_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (fieldTrace (buffers a)) s t ∧ Fields a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 22 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  have m : MemoryFrame (p.stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s) := h.writes
  have r := h.scratch
  have w_2 := h.sp
  have w_10 := h.state
  have w_11 := h.arg
  obtain ⟨s22,run22,pc22,mem22,r22,w22_2,w22_9,w22_11⟩ :
      ∃ u, Steps l.actualEntry [event p 22] s u ∧
        At (a := a) l u 24 ∧ bytes a u = (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 11 (p.request) := by
    have step := move_reg (src := 10) (dst := 9) e pc (by decide) (by decide) (by decide) p.state w_10 rfl
    obtain ⟨path,atNext⟩ := step
    have obs : observe (address l.actualEntry 22) 22 s = event p 22 := by
      unfold event
      rw [base]
      rfl
    rw [obs] at path
    exact ⟨_,path,atNext,rfl,r.regStep,
      regStep_keeps w_2 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w_11 (by decide) (by decide) (by decide)⟩
  obtain ⟨s24,run24,pc24,mem24,r24,w24_2,w24_9,w24_11,w24_12⟩ :
      ∃ u, Steps l.actualEntry [event p 24 [(.read,p.request + BitVec.ofNat 64 0,8)]] s22 u ∧
        At (a := a) l u 26 ∧ bytes a u = (bytes a s) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 11 (p.request) ∧
        HasWord u 12 (key a) := by
    have view : MemoryFrame (p.stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s22) := by rw [mem22]; exact m
    have step := read_input (dst := 12) (d := 0) e pc22 (by decide) (by decide) w22_11
      (by decide) (by decide) 0 rfl rfl (by decide) (key a) (by simpa using (request_words e view).r0)
    obtain ⟨path,atNext⟩ := step
    exact ⟨_,path,atNext,mem22,r22.regStep,
      regStep_keeps w22_2 (by decide) (by decide) (by decide),
      regStep_keeps w22_9 (by decide) (by decide) (by decide),
      regStep_keeps w22_11 (by decide) (by decide) (by decide),
      word_set (by decide) _⟩
  obtain ⟨s26,run26,pc26,mem26,r26,w26_2,w26_9,w26_11,w26_12⟩ :
      ∃ u, Steps l.actualEntry [event p 26 [(.write,slot p 104,8)]] s24 u ∧
        At (a := a) l u 28 ∧ bytes a u = (written (bytes a s) (slot p 104) (key a)) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 11 (p.request) ∧
        HasWord u 12 (key a) := by
    have grant := (stackScope e 104 (by decide) (by decide)).2
    have step := one_store8 (base := 2) (src := 12) e pc24 (by decide) (by decide) (by decide)
      (frame p) (key a) (slot p 104) w24_2 w24_12 104 rfl rfl grant grant.2.1
    obtain ⟨path,atNext⟩ := step
    have obs : observe (address l.actualEntry 26) 26 s24 = event p 26 [(.write,slot p 104,8)] := by
      unfold event
      rw [base]
      have sp : s24.regs.get? .x2 = some (frame p) := w24_2
      simp [observe,reg,sp,slot]
    rw [obs] at path
    exact ⟨_,path,atNext,storeBytes e (stackFit e.geometry (d := 104) (by decide)).2.2 grant 26 (key a) mem24,r24.storeStep,
      store_keeps w24_2 (by decide) (by decide),
      store_keeps w24_9 (by decide) (by decide),
      store_keeps w24_11 (by decide) (by decide),
      store_keeps w24_12 (by decide) (by decide)⟩
  have writtenFrame := m.trans (MemoryFrame.store _ (slot p 104) (key a) (stackFit e.geometry (d := 104) (by decide)).1)
  obtain ⟨s28,run28,pc28,mem28,r28,w28_2,w28_8,w28_9,w28_11⟩ :
      ∃ u, Steps l.actualEntry [event p 28] s26 u ∧
        At (a := a) l u 32 ∧ bytes a u = (written (bytes a s) (slot p 104) (key a)) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 11 (p.request) := by
    have step := one_add (lhs := 9) (rhs := 12) (dst := 8) e pc26 (by decide) (by decide)
      (by decide) (by decide) _ _ w26_9 w26_12 rfl
    obtain ⟨path,atNext⟩ := step
    have obs : observe (address l.actualEntry 28) 28 s26 = event p 28 := by
      unfold event
      rw [base]
      rfl
    rw [obs] at path
    exact ⟨_,path,atNext,mem26,r26.regStep,
      regStep_keeps w26_2 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w26_9 (by decide) (by decide) (by decide),
      regStep_keeps w26_11 (by decide) (by decide) (by decide)⟩
  obtain ⟨s32,run32,pc32,mem32,r32,w32_2,w32_8,w32_9,w32_11,w32_19⟩ :
      ∃ u, Steps l.actualEntry [event p 32 [(.read,p.request + BitVec.ofNat 64 8,8)]] s28 u ∧
        At (a := a) l u 36 ∧ bytes a u = (written (bytes a s) (slot p 104) (key a)) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 11 (p.request) ∧
        HasWord u 19 ((input a).start) := by
    have view : MemoryFrame (p.stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s28) := by rw [mem28]; exact writtenFrame
    have step := read_input (dst := 19) (d := 8) e pc28 (by decide) (by decide) w28_11
      (by decide) (by decide) 8 rfl rfl (by decide) ((input a).start) (request_words e view).r8
    obtain ⟨path,atNext⟩ := step
    exact ⟨_,path,atNext,mem28,r28.regStep,
      regStep_keeps w28_2 (by decide) (by decide) (by decide),
      regStep_keeps w28_8 (by decide) (by decide) (by decide),
      regStep_keeps w28_9 (by decide) (by decide) (by decide),
      regStep_keeps w28_11 (by decide) (by decide) (by decide),
      word_set (by decide) _⟩
  obtain ⟨s36,run36,pc36,mem36,r36,w36_2,w36_8,w36_9,w36_11,w36_19,w36_20⟩ :
      ∃ u, Steps l.actualEntry [event p 36 [(.read,p.request + BitVec.ofNat 64 16,8)]] s32 u ∧
        At (a := a) l u 40 ∧ bytes a u = (written (bytes a s) (slot p 104) (key a)) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 11 (p.request) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).length) := by
    have view : MemoryFrame (p.stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s32) := by rw [mem32]; exact writtenFrame
    have step := read_input (dst := 20) (d := 16) e pc32 (by decide) (by decide) w32_11
      (by decide) (by decide) 16 rfl rfl (by decide) ((input a).length) (request_words e view).r16
    obtain ⟨path,atNext⟩ := step
    exact ⟨_,path,atNext,mem32,r32.regStep,
      regStep_keeps w32_2 (by decide) (by decide) (by decide),
      regStep_keeps w32_8 (by decide) (by decide) (by decide),
      regStep_keeps w32_9 (by decide) (by decide) (by decide),
      regStep_keeps w32_11 (by decide) (by decide) (by decide),
      regStep_keeps w32_19 (by decide) (by decide) (by decide),
      word_set (by decide) _⟩
  obtain ⟨s40,run40,pc40,mem40,r40,w40_2,w40_8,w40_9,w40_11,w40_19,w40_20⟩ :
      ∃ u, Steps l.actualEntry [event p 40] s36 u ∧
        At (a := a) l u 42 ∧ bytes a u = (written (bytes a s) (slot p 104) (key a)) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 11 (p.request) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have step := one_add (lhs := 20) (rhs := 19) (dst := 20) e pc36 (by decide) (by decide)
      (by decide) (by decide) _ _ w36_20 w36_19 rfl
    obtain ⟨path,atNext⟩ := step
    have obs : observe (address l.actualEntry 40) 40 s36 = event p 40 := by
      unfold event
      rw [base]
      rfl
    rw [obs] at path
    exact ⟨_,path,atNext,mem36,r36.regStep,
      regStep_keeps w36_2 (by decide) (by decide) (by decide),
      regStep_keeps w36_8 (by decide) (by decide) (by decide),
      regStep_keeps w36_9 (by decide) (by decide) (by decide),
      regStep_keeps w36_11 (by decide) (by decide) (by decide),
      regStep_keeps w36_19 (by decide) (by decide) (by decide),
      HasWord.revalue (word_set (by decide) _) (by change (input a).length + (input a).start = _; rw [BitVec.add_comm]; rfl)⟩
  obtain ⟨s42,run42,pc42,mem42,r42,w42_2,w42_8,w42_9,w42_13,w42_19,w42_20⟩ :
      ∃ u, Steps l.actualEntry [event p 42 [(.read,p.request + BitVec.ofNat 64 24,8)]] s40 u ∧
        At (a := a) l u 44 ∧ bytes a u = (written (bytes a s) (slot p 104) (key a)) ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 8 (streamPtr a) ∧
        HasWord u 9 (p.state) ∧
        HasWord u 13 ((input a).fin) ∧
        HasWord u 19 ((input a).start) ∧
        HasWord u 20 ((input a).incoming.stop) := by
    have view : MemoryFrame (p.stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s40) := by rw [mem40]; exact writtenFrame
    have step := read_input (dst := 13) (d := 24) e pc40 (by decide) (by decide) w40_11
      (by decide) (by decide) 24 rfl rfl (by decide) ((input a).fin) (request_words e view).r24
    obtain ⟨path,atNext⟩ := step
    exact ⟨_,path,atNext,mem40,r40.regStep,
      regStep_keeps w40_2 (by decide) (by decide) (by decide),
      regStep_keeps w40_8 (by decide) (by decide) (by decide),
      regStep_keeps w40_9 (by decide) (by decide) (by decide),
      word_set (by decide) _,
      regStep_keeps w40_19 (by decide) (by decide) (by decide),
      regStep_keeps w40_20 (by decide) (by decide) (by decide)⟩
  have path : Steps l.actualEntry (fieldTrace p) s s42 :=
    run22.append (run24.append (run26.append (run28.append (run32.append (run36.append (run40.append (run42)))))))
  rw [← base] at path
  refine ⟨s42,path,?_,w42_2,w42_9,w42_8,w42_19,w42_20,w42_13,r42,pc42.frame,?_,?_⟩
  · rw [buffer_entry e]; exact pc42.pc
  · rw [mem42]; exact save_offset e.geometry h.spills _
  · rw [mem42]; exact writtenFrame

end Quic.StreamAcked.RISCV64
