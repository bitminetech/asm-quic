import Proofs.QuicStreamDropX86Execute

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}

theorem zeroTail (entry : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 62)
    (pointer : s.regs.rcx = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a))) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) (buffers a)
    ∃ t, Steps p.entry p.heapEntry [⟨addr p.entry 62, 8, [(.write, p.state + BitVec.ofNat 64 (tailField stream), 8)]⟩] s t ∧
      t.rip = addr (buffers a).entry 70 ∧ Control a t ∧ t.regs.rcx = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a)) ∧
      stateBytes (bytes t.mem) p = (clearTail stream).apply (stateBytes (bytes s.mem) p) := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) (buffers a)
  have g := entry.geometry
  have fit : tailField stream + 8 ≤ p.extent := by
    have high : a.input.heap.start ≤ a.extent :=
      Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2
    have bound := a.input.stream.beforeHeap
    unfold streamBytes at bound
    change stream + 352 ≤ a.input.heap.start at bound
    change stream + 80 + 8 ≤ a.extent
    omega
  let v := p.state + BitVec.ofNat 64 (tailField stream)
  let t := scalar p.entry s 62
  have plus : s.regs.rcx + 80 = v := by
    rw [pointer]
    simp only [v,tailField,BitVec.ofNat_add,BitVec.add_assoc,stream,p]
    rfl
  have mem : t.mem = s.mem.writeSize .q v 0 := by
    change s.mem.writeSize .q (s.regs.rcx + 80) 0 = _
    rw [plus]
  have frameW : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun i hi => offset_in g.stateValid (state_inside g.stateValid fit (by decide : 0 < 8)) hi)
  have ct : Control a t :=
    ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,
      ctl.memory.trans (frameW.weaken (fun _ h => Or.inl h)), Saved.stateWrite g ctl.saved frameW⟩
  refine ⟨t,?_,?_,ct,pointer,?_⟩
  · have run := scalarStep (callee := p.heapEntry) (s := s) 62 (by decide) (ctl.image entry)
      pc ctl.live (canonical_code entry) (by intro h; contradiction) (by intro h; contradiction) (.stop t)
    have obs : observe p.entry 62 s = ⟨addr p.entry 62, 8, [(.write, p.state + BitVec.ofNat 64 (tailField stream), 8)]⟩ := by
      change Event.mk (addr p.entry 62) 8 [(.write,s.regs.rcx + 80,8)] = _
      rw [plus]
    rw [obs] at run
    exact run
  · rfl
  · rw [mem]
    exact arena_store p s.mem g.stateValid fit 0

theorem zeroLost (entry : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 70)
    (pointer : s.regs.rcx = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a))) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) (buffers a)
    ∃ t, Steps p.entry p.heapEntry [⟨addr p.entry 70, 11, [(.write, p.state + BitVec.ofNat 64 (lostField stream), 8)]⟩] s t ∧
      t.rip = addr (buffers a).entry 81 ∧ Control a t ∧ t.regs.rcx = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a)) ∧
      stateBytes (bytes t.mem) p = (clearLost stream).apply (stateBytes (bytes s.mem) p) := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) (buffers a)
  have g := entry.geometry
  have fit : lostField stream + 8 ≤ p.extent := by
    have high : a.input.heap.start ≤ a.extent :=
      Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2
    have bound := a.input.stream.beforeHeap
    unfold streamBytes at bound
    change stream + 352 ≤ a.input.heap.start at bound
    change stream + 128 + 8 ≤ a.extent
    omega
  let v := p.state + BitVec.ofNat 64 (lostField stream)
  let t := scalar p.entry s 70
  have plus : s.regs.rcx + 128 = v := by
    rw [pointer]
    simp only [v,lostField,BitVec.ofNat_add,BitVec.add_assoc,stream,p]
    rfl
  have mem : t.mem = s.mem.writeSize .q v 0 := by
    change s.mem.writeSize .q (s.regs.rcx + 128) 0 = _
    rw [plus]
  have frameW : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun i hi => offset_in g.stateValid (state_inside g.stateValid fit (by decide : 0 < 8)) hi)
  have ct : Control a t :=
    ⟨ctl.sp,ctl.live,ctl.regs,ctl.ambient,
      ctl.memory.trans (frameW.weaken (fun _ h => Or.inl h)), Saved.stateWrite g ctl.saved frameW⟩
  refine ⟨t,?_,?_,ct,pointer,?_⟩
  · have run := scalarStep (callee := p.heapEntry) (s := s) 70 (by decide) (ctl.image entry)
      pc ctl.live (canonical_code entry) (by intro h; contradiction) (by intro h; contradiction) (.stop t)
    have obs : observe p.entry 70 s = ⟨addr p.entry 70, 11, [(.write, p.state + BitVec.ofNat 64 (lostField stream), 8)]⟩ := by
      change Event.mk (addr p.entry 70) 11 [(.write,s.regs.rcx + 128,8)] = _
      rw [plus]
    rw [obs] at run
    exact run
  · rfl
  · rw [mem]
    exact arena_store p s.mem g.stateValid fit 0

end Quic.StreamDrop.X86_64
