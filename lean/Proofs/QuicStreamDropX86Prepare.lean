import Proofs.QuicStreamDropX86Flags

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 4600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


def receiveTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 91,4,[(.read,workingStack p,8)]⟩,⟨addr p.entry 95,3,[]⟩,
   ⟨addr p.entry 98,5,[(.write,nestedOffset p,8)]⟩,⟨addr p.entry 103,5,[]⟩,
   ⟨addr p.entry 108,5,[(.write,frame p,8)]⟩]

theorem prepare (entry : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 91)
    (pointer : s.regs.rcx = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a))) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) p
    ∃ t, Steps p.entry p.heapEntry (receiveTrace p) s t ∧ t.rip = p.entry + 128 ∧
      t.regs.rsp = frame p ∧ t.ms = none ∧
      (∀ j, preserved j → t.regs.get j = a.initial.regs.get j) ∧ ambient t = ambient a.initial ∧
      MemoryFrame (allowed os p) a.initial.mem t.mem ∧ Saved p stream t.mem ∧
      t.regs.rdi = p.state ∧ t.regs.rsi = nestedOffset p ∧
      t.mem.readSize .q t.regs.rsp = p.entry + 113 ∧
      (t.mem.readSize .q t.regs.rsi).toNat = stream ∧
      ∀ i < a.extent, stateBytes (bytes t.mem) p i = stateBytes (bytes s.mem) p i := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let off := stream
  let u := scalar p.entry s 91
  let s44 := scalar p.entry u 95
  let s51 := scalar p.entry s44 98
  let s56 := scalar p.entry s51 103
  let s61 := scalar p.entry s56 108
  have geo := entry.geometry
  have offSmall : off < 2^64 := by
    have h := readLE_bound (bytes a.initial.mem) p.offset.toNat 8
    exact h
  have state : u.regs.rdi = p.state := by
    change s.mem.readSize .q s.regs.rsp = _
    rw [ctl.sp]; exact ctl.saved.state
  have head : s44.regs.rcx = BitVec.ofNat 64 off := by
    change s.regs.rcx - u.regs.rdi = _
    rw [pointer,state]
    change p.state + BitVec.ofNat 64 off - p.state = BitVec.ofNat 64 off
    bv_omega
  have ptr : s.regs.rsp + 16 = nestedOffset p := by
    rw [ctl.sp]; change frame p + 8 + 16 = frame p + 24
    rw [BitVec.add_assoc]; rfl
  have sp : s.regs.rsp - 8 = frame p := by rw [ctl.sp]; exact BitVec.add_sub_cancel _ _
  have mem51 : s51.mem = s44.mem.writeSize .q (nestedOffset p) (BitVec.ofNat 64 off) := by
    change s44.mem.writeSize .q (s.regs.rsp + 16) s44.regs.rcx = _
    rw [ptr,head]
  have mem61 : s61.mem = s51.mem.writeSize .q (frame p + BitVec.ofNat 64 0) (addr p.entry 113) := by
    change s51.mem.writeSize .q (s.regs.rsp - 8) _ = _
    rw [sp,show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _]
  have w51 : MemoryFrame (p.stackWrite os.profile).Contains s44.mem s51.mem := by
    rw [mem51]; exact stack_store geo _ 24 (by decide) _
  have w61 : MemoryFrame (p.stackWrite os.profile).Contains s51.mem s61.mem := by
    rw [mem61]; exact stack_store geo _ 0 (by decide) _
  have m51 := ctl.memory.trans (w51.weaken (fun _ h => Or.inr h))
  have m61 := m51.trans (w61.weaken (fun _ h => Or.inr h))
  have image : readsImage a.initial.mem.read p.entry x86Image := by
    simpa [p,buffers,entry.caller] using entry.wrapperImage
  have img51 := m51.image image (wrapper_outside geo)
  have code := canonical_code entry
  have steps : Steps p.entry p.heapEntry (receiveTrace p) s s61 := by
    have dest : canonical (p.entry+128) = true := by
      change canonical (a.caller.actualEntry+128) = true
      rw [entry.caller]; exact entry.canonicalReceive
    have i := ctl.image entry
    have run := scalarStep (callee := p.heapEntry) (s := s) 91 (by decide) i pc ctl.live code
      (fun h => by cases h) (fun h => by cases h)
      (scalarStep (s := u) 95 (by decide) i rfl ctl.live code
      (fun h => by cases h) (fun h => by cases h)
      (scalarStep (s := s44) 98 (by decide) i rfl ctl.live code
      (fun h => by cases h) (fun h => by cases h)
      (scalarStep (s := s51) 103 (by decide) img51 rfl ctl.live code
      (fun h => by cases h) (fun h => by cases h)
      (scalarStep (s := s56) 108 (by decide) img51 rfl ctl.live code
      (fun h => by cases h) (fun h => by cases h) (.stop s61) (fun _ => dest))
      (fun h => by cases h)) (fun h => by cases h)) (fun h => by cases h)) (fun h => by cases h)
    have ptr51 : s44.regs.rsp+16 = nestedOffset p := ptr
    have sp61 : s56.regs.rsp-8 = frame p := sp
    simpa only [observe,receiveTrace,ctl.sp,ptr51,sp61] using run
  have saved := (ctl.saved.stackWrite geo 24 (Or.inr rfl) (BitVec.ofNat 64 off))
      |>.stackWrite geo 0 (Or.inl rfl) (addr p.entry 113)
  have ret : s61.mem.readSize .q s61.regs.rsp = p.entry + 113 := by
    change s61.mem.readSize .q (s.regs.rsp-8) = _
    rw [sp,mem61]
    have h := stack_written geo s51.mem 0 (by decide) (addr p.entry 113)
    rw [show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at h ⊢
    exact h
  have word : (s61.mem.readSize .q s61.regs.rsi).toNat = off := by
    change (s61.mem.readSize .q (s.regs.rsp+16)).toNat = _
    rw [ptr,mem61]
    change ((s51.mem.writeSize .q _ _).readSize .q (frame p + BitVec.ofNat 64 24)).toNat = _
    rw [stack_keep geo s51.mem 24 0 (by decide) (by decide) (by decide),mem51]
    change ((s44.mem.writeSize .q (frame p + BitVec.ofNat 64 24) _).readSize .q _).toNat = _
    rw [stack_written geo s44.mem 24 (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt offSmall]
  have keep := (w51.trans w61).state geo.stateValid (fun v h w =>
    geo.stateApart (p.stackRead os.profile) (by simp [p]) v h (write_is_readable_stack os p v w))
  refine ⟨s61,steps,rfl,sp,ctl.live,?_,ctl.ambient,m61,?_,state,ptr,ret,word,keep⟩
  · intro r hr
    have old := ctl.regs r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact old
  · rw [mem61,mem51]; exact saved

end Quic.StreamDrop.X86_64
