import Proofs.QuicStreamDropARM64Execute

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

theorem Saved.stateWrite {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {initial : State} {stream : Nat} {m t : Memory} (saved : Saved p initial stream m)
    (writes : MemoryFrame p.stateRegion.Contains m t) : Saved p initial stream t := by
  have same (off : Nat) (fit : off + 8 ≤ 48) :
      t.read64 (frame p + BitVec.ofNat 64 off) = m.read64 (frame p + BitVec.ofNat 64 off) := by
    apply writes.read64
    intro i hi bad
    exact geo.stateApart (p.stackRead os.profile) (by simp) _ bad
      (stack_mem geo fit (by decide) i hi)
  have noOffset : frame p + BitVec.ofNat 64 0 = frame p := by exact BitVec.add_zero _
  have fp := same 0 (by decide)
  rw [noOffset] at fp
  exact ⟨fp.trans saved.fp, (same 8 (by decide)).trans saved.lr,
    (same 16 (by decide)).trans saved.state, (same 24 (by decide)).trans saved.stream⟩


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

theorem zeroTail (entry : Loaded l a) (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 64)
    (pointer : reg s 9 = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a))) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) (buffers a)
    ∃ t, Steps p.entry p.heapEntry [⟨pcAt p 64, 4, [(.write, p.state + BitVec.ofNat 64 (tailField stream), 8)]⟩] s t ∧
      t.pc = pcAt (buffers a) 68 ∧ Control a t ∧ reg t 9 = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a)) ∧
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
  let t := scalar s 16
  have plus : reg s 9 + 80 = v := by
    rw [pointer]
    simp only [v,tailField,BitVec.ofNat_add,BitVec.add_assoc,stream,p]
    rfl
  have mem : t.mem = s.mem.write64 v 0 := by
    change s.mem.write64 (reg s 9 + 80) 0 = _
    rw [plus]
  have frameW : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun i hi => offset_in g.stateValid (state_inside g.stateValid fit (by decide : 0 < 8)) hi)
  have ct : Control a t :=
    ⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,ctl.regs,
      ctl.memory.trans (frameW.weaken (fun _ h => Or.inl h)), Saved.stateWrite g ctl.saved frameW⟩
  refine ⟨t,?_,?_,ct,pointer,?_⟩
  · have grant : Grant s 16 := by
      change s.mem.canWrite (reg s 9 + 80) 8 = true
      rw [plus,ctl.memory.writeable]
      exact entry.writable _ _ (Or.inl (state_inside g.stateValid fit (by decide)))
    have run := scalarStep (callee := p.heapEntry) (s := s) ⟨16, by decide⟩
      (ctl.image entry) ctl.live pc grant (.stop t)
    have obs : observe p.entry 16 s = ⟨pcAt p 64, 4, [(.write, p.state + BitVec.ofNat 64 (tailField stream), 8)]⟩ := by
      change Event.mk (pcAt p 64) 4 [(.write,reg s 9 + 80,8)] = _
      rw [plus]
    rw [obs] at run
    exact run
  · change s.pc + 4 = _
    rw [pc]
    unfold pcAt
    rw [BitVec.add_assoc]
    rfl
  · rw [mem]
    exact arena_store p s.mem g.stateValid fit (by decide : 0 < 2^64)

theorem zeroLost (entry : Loaded l a) (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 68)
    (pointer : reg s 9 = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a))) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) (buffers a)
    ∃ t, Steps p.entry p.heapEntry [⟨pcAt p 68, 4, [(.write, p.state + BitVec.ofNat 64 (lostField stream), 8)]⟩] s t ∧
      t.pc = pcAt (buffers a) 72 ∧ Control a t ∧ reg t 9 = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a)) ∧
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
  let t := scalar s 17
  have plus : reg s 9 + 128 = v := by
    rw [pointer]
    simp only [v,lostField,BitVec.ofNat_add,BitVec.add_assoc,stream,p]
    rfl
  have mem : t.mem = s.mem.write64 v 0 := by
    change s.mem.write64 (reg s 9 + 128) 0 = _
    rw [plus]
  have frameW : MemoryFrame p.stateRegion.Contains s.mem t.mem := by
    rw [mem]
    exact MemoryFrame.word _ _ _ (fun i hi => offset_in g.stateValid (state_inside g.stateValid fit (by decide : 0 < 8)) hi)
  have ct : Control a t :=
    ⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,ctl.regs,
      ctl.memory.trans (frameW.weaken (fun _ h => Or.inl h)), Saved.stateWrite g ctl.saved frameW⟩
  refine ⟨t,?_,?_,ct,pointer,?_⟩
  · have grant : Grant s 17 := by
      change s.mem.canWrite (reg s 9 + 128) 8 = true
      rw [plus,ctl.memory.writeable]
      exact entry.writable _ _ (Or.inl (state_inside g.stateValid fit (by decide)))
    have run := scalarStep (callee := p.heapEntry) (s := s) ⟨17, by decide⟩
      (ctl.image entry) ctl.live pc grant (.stop t)
    have obs : observe p.entry 17 s = ⟨pcAt p 68, 4, [(.write, p.state + BitVec.ofNat 64 (lostField stream), 8)]⟩ := by
      change Event.mk (pcAt p 68) 4 [(.write,reg s 9 + 128,8)] = _
      rw [plus]
    rw [obs] at run
    exact run
  · change s.pc + 4 = _
    rw [pc]
    unfold pcAt
    rw [BitVec.add_assoc]
    rfl
  · rw [mem]
    exact arena_store p s.mem g.stateValid fit (by decide : 0 < 2^64)

end Quic.StreamDrop.ARM64
