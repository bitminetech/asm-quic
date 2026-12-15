import Proofs.QuicStreamDropRISCV64Flags

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 4600000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}



def receiveStep (base dest : Address) (s : RAMMachine) : RAMMachine :=
  put (put (put (stage base 78 s) .nextPC dest) .x1 (address base 82)) .PC dest

theorem one_receive {a : Invocation} {l : Load .linuxRV} (entry : Loaded l a) {s : RAMMachine}
    (h : At (a := a) l s 78)
    (target : address l.actualEntry 78 + sign_extend (m := 64) (50 : BitVec 21) = (l.actualEntry+128)) :
    let t := receiveStep l.actualEntry (l.actualEntry+128) s
    Steps l.actualEntry a.callee.actualEntry [observe (address l.actualEntry 78) 78 s] s t ∧
      t.regs.get? .PC = some (l.actualEntry+128) ∧ CallFrame a t := by
  let st := stage l.actualEntry 78 s
  have f := h.frame.trans (stage_frame a l.actualEntry 78 s)
  have pc : st.regs.get? .PC = some (address l.actualEntry 78) :=
    (read_put_other _ _ _ _ (by decide)).trans h.pc
  have next : st.regs.get? .nextPC = some (address l.actualEntry 82) := by
    unfold st stage
    rw [read_put,address,address,BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (l.actualEntry+128) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have h := entry.codeAligned.1; simp [BitVec.toNat_add]; omega)
  have effect := callEffect st _ _ (50) pc next (target.symm ▸ aligned) (entry.live _ f).2.1
  rw [target] at effect
  have ran := retire_linked_at entry h (by decide) (l.actualEntry+128) effect
    ((read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _))
  have g := f.scratch .nextPC (l.actualEntry+128) (by simp [ScratchRegister]) f.present.1 f.present.2
  exact ⟨.wrapper (by decide) h.pc ran (.stop _),read_put _ _ _,
    (g.bookkeeping .x1 (address l.actualEntry 82) (Or.inl rfl) g.present.1 g.present.2).pc _⟩


def receiveTrace (p : Buffers) : List Event :=
  [event p 68 [(.read,slot p 0,8)],event p 70,event p 74 [(.write,slot p 16,8)],event p 76,event p 78]

theorem prepare (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 68)
    (stream : HasWord s 5 (ptr (buffers a) (streamOf a))) :
    let p := buffers a
    ∃ t, Steps l.actualEntry a.callee.actualEntry (receiveTrace p) s t ∧
      t.regs.get? .PC = some (l.actualEntry+128) ∧ t.regs.get? .x1 = some (address p.entry 82) ∧
      Control a t ∧ t.regs.get? .x10 = some p.state ∧ t.regs.get? .x11 = some (nestedOffset p) ∧
      readLE (bytes a t) (nestedOffset p).toNat 8 = streamOf a ∧
      ∀ i < a.extent, stateBytes (bytes a t) p i = stateBytes (bytes a s) p i := by
  let p := buffers a
  let off := streamOf a
  have small : off < 2^64 := by
    have h := readLE_bound (bytes a a.initial) p.offset.toNat 8
    exact h
  let m := bytes a s
  have mStart : bytes a s = m := rfl
  have g := e.geometry
  have sp := ctl.sp
  obtain ⟨s24,run24,pc24,m24,w24_2,w24_5,w24_10⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 68 [(.read,slot p 0,8)]] s u ∧
        At (a := a) l u 70 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) ∧
        HasWord u 10 (p.state) := by
    have step := one_load8 (src := 2) (dst := 10) e pc (by decide) (by decide) (by decide) (frame p) sp 0 (by rfl)
      (slot p 0) (by rfl) (stackScope e 0 (by decide) (by decide)).1
    have obs : observe (address l.actualEntry 68) 68 s = event p 68 [(.read,slot p 0,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s.regs.get? .x2 = some (frame p) := sp
      simp only [observe,reg,word,Option.getD_some]
      simp [slot]
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 68 s 10 (mappedBytes (mapping a s) (slot p 0) 8)) (t := s) rfl).trans mStart
    have fresh := word_set (s := s) (n := 10) (base := l.actualEntry) (off := 68) (by decide) (mappedBytes (mapping a s) (slot p 0) 8)
    have eq : mappedBytes (mapping a s) (slot p 0) 8 = p.state := by
      rw [mappedWord (stackFit e.geometry (d := 0) (by decide)).2.2 mStart]
      exact ctl.saved.state
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps sp (by decide) (by decide) (by decide),
      regStep_keeps stream (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s34,run34,pc34,m34,w34_2,w34_6,w34_10⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 70] s24 u ∧
        At (a := a) l u 74 ∧ bytes a u = m ∧ HasWord u 2 (frame p) ∧
        HasWord u 6 (BitVec.ofNat 64 off) ∧ HasWord u 10 p.state := by
    have step := one_reg (n := 6) e pc24 (by decide) (by decide) (ptr p off - p.state) (by
      have left := stage_reads l.actualEntry 70 5 (ptr p off) (by decide) w24_5
      have right := stage_reads l.actualEntry 70 10 p.state (by decide) w24_10
      change (execute_RTYPE (r 10) (r 5) (r 6) .SUB).run _ = _
      change (rX_bits (r 5)).run _ = .ok _ _ at left
      change (rX_bits (r 10)).run _ = .ok _ _ at right
      simp only [execute_RTYPE,run_bind,left,right,run_pure]
      erw [Quic.HeapFree.RISCV64.xregWrite _ 6 (by decide) _]
      rfl)
    have obs : observe (address l.actualEntry 70) 70 s24 = event p 70 := by
      unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
    rw [obs] at step
    have eq : ptr p off - p.state = BitVec.ofNat 64 off := by unfold ptr; bv_omega
    rw [eq] at step
    exact ⟨_,step.1,step.2,(bytes_mem_congr (a := a) (s := regStep l.actualEntry 70 s24 6
      (BitVec.ofNat 64 off)) (t := s24) rfl).trans m24,
      regStep_keeps w24_2 (by decide) (by decide) (by decide),word_set (n := 6) (by decide) _,
      regStep_keeps w24_10 (by decide) (by decide) (by decide)⟩
  obtain ⟨s38,run38,pc38,m38,w38_2,w38_10⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 74 [(.write,slot p 16,8)]] s34 u ∧
        At (a := a) l u 76 ∧ bytes a u = written m (slot p 16) (BitVec.ofNat 64 off) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) := by
    have step := one_store8 (base := 2) (src := 6) e pc34 (by decide) (by decide) (by decide) (frame p) (BitVec.ofNat 64 off) (slot p 16) w34_2 w34_6
      16 (by rfl) (by rfl) (stackScope e 16 (by decide) (by decide)).2 (stackScope e 16 (by decide) (by decide)).2.2.1
    have obs : observe (address l.actualEntry 74) 74 s34 = event p 74 [(.write,slot p 16,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s34.regs.get? .x2 = some (frame p) := w34_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := storeBytes e (stackFit e.geometry (d := 16) (by decide)).2.2 (stackScope e 16 (by decide) (by decide)).2 74 (BitVec.ofNat 64 off) m34
    exact ⟨_,run,pc,mem,store_keeps w34_2 (by decide) (by decide),
      store_keeps w34_10 (by decide) (by decide)⟩
  obtain ⟨s40,run40,pc40,m40,w40_2,w40_10,w40_11⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 76] s38 u ∧
        At (a := a) l u 78 ∧ bytes a u = written m (slot p 16) (BitVec.ofNat 64 off) ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (p.state) ∧
        HasWord u 11 (nestedOffset p) := by
    have step := one_addi (src := 2) (dst := 11) e pc38 (by decide) (by decide) (by decide) (frame p) w38_2 (16) (by rfl)
    have obs : observe (address l.actualEntry 76) 76 s38 = event p 76 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 76 s38 11 ((frame p) + sign_extend (m := 64) (16 : BitVec 12))) (t := s38) rfl).trans m38
    have fresh := word_set (s := s38) (n := 11) (base := l.actualEntry) (off := 76) (by decide) ((frame p) + sign_extend (m := 64) (16 : BitVec 12))
    have eq : (frame p) + sign_extend (m := 64) (16 : BitVec 12) = nestedOffset p := by rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w38_2 (by decide) (by decide) (by decide),
      regStep_keeps w38_10 (by decide) (by decide) (by decide),
      result⟩

  obtain ⟨run42,calleePC,fr⟩ := one_receive e pc40 (by unfold address; rw [BitVec.add_assoc];rfl)
  have obs : observe (address l.actualEntry 78) 78 s40 = event p 78 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  rw [obs] at run42
  let u := receiveStep l.actualEntry (l.actualEntry+128) s40
  let mid := m
  have finalMem : bytes a u = written mid (slot p 16) (BitVec.ofNat 64 off) :=
    (bytes_mem_congr (s := u) (t := s40) rfl).trans m40
  have stackFrame : MemoryFrame (p.stackWrite .linuxRV).Contains mid (bytes a u) := by
    rw [finalMem]
    exact MemoryFrame.store _ _ _ (r := p.stackWrite .linuxRV) (stackFit g (d := 16) (by decide)).1
  have k : Control a u := by
    refine ⟨fr,?_,ctl.memory.trans (stackFrame.weaken (fun _ h => Or.inr h)),?_⟩
    · change u.regs.get? .x2 = some (frame p)
      unfold u receiveStep stage
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact w40_2
    · rw [finalMem]
      exact ctl.saved.loan g _
  refine ⟨u,steps_append run24 (steps_append run34 (steps_append run38 (steps_append run40 run42))),
    calleePC,?_,k,?_,?_,?_,stackFrame.state g⟩
  · rw [show p.entry = _ from buffer_entry e]
    unfold u receiveStep
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · unfold u receiveStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w40_10
  · unfold u receiveStep stage
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact w40_11
  · rw [finalMem]
    have word := congrArg BitVec.toNat (wordWritten mid (slot p 16) (BitVec.ofNat 64 off))
    rw [wordAt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      Nat.mod_eq_of_lt (by exact readLE_bound _ _ 8)] at word
    exact word

end Quic.StreamDrop.RISCV64
