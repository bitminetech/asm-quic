import Proofs.QuicStreamDropARM64Flags

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 4600000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}
private theorem save_offset {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {initial : State} {stream : Nat} {m t : Memory} (saved : Saved p initial stream m)
    (writes : MemoryFrame p.stateRegion.Contains m t) (payload : Address) :
    Saved p initial stream (t.write64 (nestedOffset p) payload) := by
  have same (off : Nat) (fit : off + 8 ≤ 48) :
      t.read64 (frame p + BitVec.ofNat 64 off) = m.read64 (frame p + BitVec.ofNat 64 off) := by
    apply writes.read64
    intro i hi bad
    exact geo.stateApart (p.stackRead os.profile) (by simp) _ bad
      (stack_mem geo fit (by decide) i hi)
  have keep (off : Nat) (fit : off + 8 ≤ 32) :
      (t.write64 (nestedOffset p) payload).read64 (frame p + BitVec.ofNat 64 off) =
      m.read64 (frame p + BitVec.ofNat 64 off) :=
    (stack_keep geo t off 32 (by omega) (by decide) (Or.inl fit) payload).trans (same off (by omega))
  have noOffset : frame p + BitVec.ofNat 64 0 = frame p := by exact BitVec.add_zero _
  have fp := keep 0 (by decide)
  rw [noOffset] at fp
  exact ⟨fp.trans saved.fp, (keep 8 (by decide)).trans saved.lr,
    (keep 16 (by decide)).trans saved.state, (keep 24 (by decide)).trans saved.stream⟩


def receiveTrace (p : Buffers) : List Event :=
  [⟨pcAt p 84,4,[(.read,frame p+16,8)]⟩,⟨pcAt p 88,4,[]⟩,
   ⟨pcAt p 92,4,[(.write,nestedOffset p,8)]⟩,⟨pcAt p 96,4,[]⟩,⟨pcAt p 100,4,[]⟩]

theorem prepare {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}
    (entry : Loaded l a) (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 84)
    (pointer : reg s 9 = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a))) :
    let p := buffers a
    ∃ t, Steps p.entry p.heapEntry (receiveTrace p) s t ∧ t.pc = p.entry + 144 ∧
      Control a t ∧ reg t 0 = p.state ∧ reg t 1 = nestedOffset p ∧ reg t 30 = p.entry + 104 ∧
      (t.mem.read64 (reg t 1)).toNat = offsetWord (bytes a.initial.mem) p ∧
      ∀ i < a.extent, stateBytes (bytes t.mem) p i = stateBytes (bytes s.mem) p i := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let u := scalar s 21
  let v := scalar u 22
  let w := scalar v 23
  let x := scalar w 24
  let y := scalar x 25
  have small : stream < 2^64 := by
    have h := readLE_bound (bytes a.initial.mem) p.offset.toNat 8
    exact h
  have state : reg u 0 = p.state := by
    change s.mem.read64 (s.sp + 16) = _
    rw [ctl.sp]; exact ctl.saved.state
  have off : reg v 10 = BitVec.ofNat 64 stream := by
    change reg s 9 - reg u 0 = _
    rw [state, pointer]
    change p.state + BitVec.ofNat 64 stream - p.state = BitVec.ofNat 64 stream
    bv_omega
  have mem : w.mem = s.mem.write64 (nestedOffset p) (BitVec.ofNat 64 stream) := by
    change s.mem.write64 (s.sp+32) (reg v 10) = _
    rw [off,ctl.sp]; rfl
  have write : MemoryFrame (p.stackRead os.profile).Contains s.mem w.mem := by
    rw [mem]; exact stack_store entry.geometry _ 32 (by decide) _
  have memory := ctl.memory.trans (write.weaken fun _ hit =>
    Or.inr (by rwa [stackWrite_arm, ← stackRead_arm]))
  have img := ctl.image entry
  have img' := write.wrapper img (fun i hi => stack_outside_wrapper entry.geometry i hi)
  have align := spAligned_of_mod s (ctl.sp.symm ▸ frame_mod entry.geometry entry.stackAligned)
  have g21 : Grant s 21 := by
    refine ⟨align,?_⟩
    rw [ctl.sp]; exact read_at_frame ctl entry 16 (by decide)
  have g23 : Grant v 23 := by
    change s.spAligned = true ∧ s.mem.canWrite (s.sp+32) 8 = true
    rw [ctl.sp,ctl.memory.writeable]
    refine ⟨align,entry.writable _ _ (Or.inr ?_)⟩
    rw [stackWrite_arm, ← stackRead_arm]
    exact stack_inside entry.geometry (off := 32) (by decide) (by decide)
  have pcu : u.pc = pcAt p 88 := by
    change s.pc + 4 = _
    rw [pc]
    unfold pcAt
    rw [BitVec.add_assoc]; rfl
  have pcv : v.pc = pcAt p 92 := by
    change u.pc + 4 = _
    rw [pcu]
    unfold pcAt
    rw [BitVec.add_assoc]; rfl
  have pcw : w.pc = pcAt p 96 := by
    change v.pc + 4 = _
    rw [pcv]
    unfold pcAt
    rw [BitVec.add_assoc]; rfl
  have pcx : x.pc = pcAt p 100 := by
    change w.pc + 4 = _
    rw [pcw]
    unfold pcAt
    rw [BitVec.add_assoc]; rfl
  have run : Steps p.entry p.heapEntry (receiveTrace p) s y := by
    have steps := scalarStep (callee := p.heapEntry) (s := s) ⟨21,by decide⟩ img ctl.live pc g21
      (scalarStep (s := u) ⟨22,by decide⟩ img ctl.live pcu trivial
      (scalarStep (s := v) ⟨23,by decide⟩ img ctl.live pcv g23
      (scalarStep (s := w) ⟨24,by decide⟩ img' ctl.live pcw trivial
      (scalarStep (s := x) ⟨25,by decide⟩ img' ctl.live pcx trivial (.stop y)))))
    have same : v.sp + 32 = nestedOffset p := by change s.sp+32 = _; rw [ctl.sp]; rfl
    simpa only [observe,receiveTrace,ctl.sp,same] using steps
  have arg1 : reg y 1 = nestedOffset p := by change s.sp+32 = _; rw [ctl.sp]; rfl
  refine ⟨y,run,?_,⟨ctl.sp,ctl.live,ctl.vregs,ctl.fp,?_,memory,?_⟩,state,arg1,?_,?_,?_⟩
  · change x.pc + 44 = _
    rw [pcx]; unfold pcAt; rw [BitVec.add_assoc]; rfl
  · intro j hi n29 n30
    have h0 : j ≠ 0#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    have h1 : j ≠ 1#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
    have h10 : j ≠ 10#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (10#5).toNat) hi
    change ((((s.regs.write 0 (s.mem.read64 (s.sp+16))).write 10 (reg s 9 - reg u 0)).write 1
      (s.sp+32)).write 30 (x.pc+4)).read j = _
    have old := ctl.regs j hi n29 n30
    simp [RegFile.read,RegFile.write,h0,h1,h10,n30] at old ⊢
    exact old
  · change Saved p a.initial stream w.mem
    rw [mem]
    exact save_offset entry.geometry ctl.saved (MemoryFrame.refl _ _) _
  · change x.pc + 4 = _
    rw [pcx]; unfold pcAt; rw [BitVec.add_assoc]; rfl
  · change (w.mem.read64 (reg y 1)).toNat = stream
    rw [mem,arg1]
    have fact := stack_written entry.geometry s.mem 32 (by decide) (BitVec.ofNat 64 stream)
    change (s.mem.write64 (nestedOffset p) _).read64 (nestedOffset p) = _ at fact
    rw [fact,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · exact write.state entry.geometry.stateValid
      (fun _ inside stack => entry.geometry.stateApart _ List.mem_cons_self _ inside stack)

end Quic.StreamDrop.ARM64
