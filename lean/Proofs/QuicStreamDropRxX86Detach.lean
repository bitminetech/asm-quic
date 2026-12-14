import Proofs.QuicHeapAllocX86Invariant
import Proofs.QuicStreamDropRxX86ReadNext

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def updateStore (b : Address) (s : Cpu) : Cpu :=
  scalar b (scalar b (scalar b (scalar b s 44) 51) 56) 61

def updateStoreTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨addr p.entry 44,7,[(.write,headAddress p stream,8)]⟩,
   ⟨addr p.entry 51,5,[(.write,nestedOffset p,8)]⟩,⟨addr p.entry 56,5,[]⟩,
   ⟨addr p.entry 61,5,[(.write,frame p,8)]⟩]

theorem arena_store (p : Buffers) (m : Mem) (valid : p.stateRegion.Valid)
    {off : Nat} (fit : off + 8 ≤ p.extent) (value : Nat) :
    stateBytes (bytes (m.writeSize .q (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value))) p =
      (Write.mk off 8 value).apply (stateBytes (bytes m) p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0,p.state,0,0,0,0,p.extent⟩
  have nat : (p.state + BitVec.ofNat 64 off).toNat = p.state.toNat + off :=
    offset_nat valid fit (by decide : 0 < 8)
  have endFit : (p.state + BitVec.ofNat 64 off).toNat+8 ≤ 2^64 := by
    change p.state.toNat+p.extent ≤ 2^64 at valid
    omega
  have formula := Quic.HeapAlloc.X86_64.writeWord m _ value endFit
  rw [nat] at formula
  change stateBytes (Quic.HeapAlloc.X86_64.bytes _) p = _
  rw [formula]
  exact Quic.HeapAlloc.Registered.relocate_writes (bytes m) q [⟨off,8,value⟩]

structure CallReady {os : OS} (a : Invocation os) (old ready : Cpu) (off next : Nat) : Prop where
  steps : Steps (buffers a).entry (buffers a).heapEntry
    (updateStoreTrace (buffers a) (offsetWord (bytes a.initial.mem) (buffers a))) old ready
  pc : ready.rip = a.callee.actualEntry
  sp : ready.regs.rsp = frame (buffers a)
  live : ready.ms = none
  regs : ∀ r, preserved r → ready.regs.get r = a.initial.regs.get r
  env : ambient ready = ambient a.initial
  memory : MemoryFrame (allowed os (buffers a)) a.initial.mem ready.mem
  saved : Saved (buffers a) (offsetWord (bytes a.initial.mem) (buffers a)) ready.mem
  arg0 : ready.regs.rdi = (buffers a).state
  arg1 : ready.regs.rsi = nestedOffset (buffers a)
  ret : ready.mem.readSize .q ready.regs.rsp = (buffers a).entry + 66
  word : (ready.mem.readSize .q ready.regs.rsi).toNat = off
  view : ∀ i < a.extent, stateBytes (bytes ready.mem) (buffers a) i =
    (Write.mk (StreamDropRx.headField (offsetWord (bytes a.initial.mem) (buffers a))) 8 next).apply
       (stateBytes (bytes old.mem) (buffers a)) i

theorem Saved.stateWrite {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {stream : Nat} {m t : Mem} (saved : Saved p stream m)
    (writes : MemoryFrame p.stateRegion.Contains m t) : Saved p stream t := by
  have same (off : Nat) (fit : off + 8 ≤ 40) :
      t.readSize .q (frame p + BitVec.ofNat 64 off) = m.readSize .q (frame p + BitVec.ofNat 64 off) := by
    apply writes.read64
    intro i hi bad
    exact geo.stateApart (p.stackRead os.profile) (by simp) _ bad
      (stack_mem geo fit (by decide) i hi)
  have mid : workingStack p + 8 = frame p + BitVec.ofNat 64 16 := by
    unfold workingStack; rw [BitVec.add_assoc]; rfl
  have ret : p.sp = frame p + BitVec.ofNat 64 32 := by unfold frame; bv_omega
  refine ⟨(same 8 (by decide)).trans saved.state,?_,?_⟩
  · rw [mid,same 16 (by decide),← mid]; exact saved.stream
  · rw [ret,same 32 (by decide),← ret]; exact saved.returning

theorem Saved.stackWrite {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {stream : Nat} {m : Mem} (saved : Saved p stream m) (d : Nat) (which : d = 0 ∨ d = 24)
    (v : Address) : Saved p stream (m.writeSize .q (frame p + BitVec.ofNat 64 d) v) := by
  have mid : workingStack p + 8 = frame p + BitVec.ofNat 64 16 := by
    unfold workingStack; rw [BitVec.add_assoc]; rfl
  have ret : p.sp = frame p + BitVec.ofNat 64 32 := by unfold frame; bv_omega
  refine ⟨(stack_keep geo m 8 d (by decide) (by omega) (by omega) v).trans saved.state,?_,?_⟩
  · rw [mid,stack_keep geo m 16 d (by decide) (by omega) (by omega),← mid]; exact saved.stream
  · rw [ret,stack_keep geo m 32 d (by decide) (by omega) (by omega),← ret]; exact saved.returning

theorem store_next {os : OS} {l : Load os.profile} {a : Invocation os}
    {s : Cpu} (entry : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 44)
    (state : s.regs.rdi = (buffers a).state)
    (streamReg : s.regs.rcx = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a)))
    {off next : Nat} (offSmall : off < 2^64)
    (head : s.regs.rdx = BitVec.ofNat 64 off) (tail : s.regs.rax = BitVec.ofNat 64 next) :
    CallReady a s (updateStore (buffers a).entry s) off next := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let s44 := scalar p.entry s 44
  let s51 := scalar p.entry s44 51
  let s56 := scalar p.entry s51 56
  let s61 := scalar p.entry s56 61
  have geo := entry.geometry
  have sr : s.regs.rcx + 304 = headAddress p stream := by
    rw [streamReg]
    change p.state + BitVec.ofNat 64 stream + BitVec.ofNat 64 304 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl
  have ptr : s.regs.rsp + 16 = nestedOffset p := by
    rw [ctl.sp]; change frame p + 8 + 16 = frame p + 24
    rw [BitVec.add_assoc]; rfl
  have sp : s.regs.rsp - 8 = frame p := by rw [ctl.sp]; exact BitVec.add_sub_cancel _ _
  have mem44 : s44.mem = s.mem.writeSize .q (headAddress p stream) (BitVec.ofNat 64 next) := by
    change s.mem.writeSize .q (s.regs.rcx + 304) s.regs.rax = _
    rw [sr,tail]
  have mem51 : s51.mem = s44.mem.writeSize .q (nestedOffset p) (BitVec.ofNat 64 off) := by
    change s44.mem.writeSize .q (s.regs.rsp + 16) s.regs.rdx = _
    rw [ptr,head]
  have mem61 : s61.mem = s51.mem.writeSize .q (frame p + BitVec.ofNat 64 0) (addr p.entry 66) := by
    change s51.mem.writeSize .q (s.regs.rsp - 8) _ = _
    rw [sp,show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _]
  have fit := state_inside geo.stateValid (streamHeadFits a) (by decide : 0 < 8)
  have w44 : MemoryFrame p.stateRegion.Contains s.mem s44.mem := by
    rw [mem44]
    exact MemoryFrame.word _ _ _ (fun i hi => offset_in geo.stateValid fit hi)
  have w51 : MemoryFrame (p.stackWrite os.profile).Contains s44.mem s51.mem := by
    rw [mem51]; exact stack_store geo _ 24 (by decide) _
  have w61 : MemoryFrame (p.stackWrite os.profile).Contains s51.mem s61.mem := by
    rw [mem61]; exact stack_store geo _ 0 (by decide) _
  have m44 := ctl.memory.trans (w44.weaken (fun _ h => Or.inl h))
  have m51 := m44.trans (w51.weaken (fun _ h => Or.inr h))
  have m61 := m51.trans (w61.weaken (fun _ h => Or.inr h))
  have image : readsImage a.initial.mem.read p.entry x86Image := by
    simpa [p,buffers,entry.caller] using entry.wrapperImage
  have img44 := m44.image image (wrapper_outside geo)
  have img51 := m51.image image (wrapper_outside geo)
  have code := canonical_code entry
  have steps : Steps p.entry p.heapEntry (updateStoreTrace p stream) s s61 := by
    have run := scalarStep (callee := p.heapEntry) 44 (by decide) (ctl.image entry) pc ctl.live code
      (fun h => by contradiction) (fun h => by contradiction)
      (scalarStep (s := s44) 51 (by decide) img44 rfl ctl.live code
      (fun h => by contradiction) (fun h => by contradiction)
      (scalarStep (s := s51) 56 (by decide) img51 rfl ctl.live code
      (fun h => by contradiction) (fun h => by contradiction)
      (scalarStep (s := s56) 61 (by decide) img51 rfl ctl.live code
      (fun _ => canonical_release entry) (fun h => by contradiction) (.stop s61))))
    have ptr51 : s44.regs.rsp+16 = nestedOffset p := ptr
    have sp61 : s56.regs.rsp-8 = frame p := sp
    simpa only [observe,updateStoreTrace,sr,ptr51,sp61] using run
  have saved := ((ctl.saved.stateWrite geo w44).stackWrite geo 24 (Or.inr rfl) (BitVec.ofNat 64 off))
      |>.stackWrite geo 0 (Or.inl rfl) (addr p.entry 66)
  have ret : s61.mem.readSize .q s61.regs.rsp = p.entry + 66 := by
    change s61.mem.readSize .q (s.regs.rsp-8) = _
    rw [sp,mem61]
    have h := stack_written geo s51.mem 0 (by decide) (addr p.entry 66)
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
  refine ⟨steps,?_,sp,ctl.live,?_,ctl.ambient,m61,?_,state,ptr,ret,word,?_⟩
  · change p.entry + 66 - 48274 = _
    rw [(actual_release entry).2.1]; simp [p,buffers,entry.caller]
  · intro r hr
    have old := ctl.regs r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact old
  · change Saved p stream s61.mem
    rw [mem61,mem51]; exact saved
  · intro i hi
    change stateBytes (bytes s61.mem) p i = _
    rw [keep i hi,mem44]
    exact congrFun (arena_store p s.mem geo.stateValid (streamHeadFits a) next) i

end Quic.StreamDropRx.X86_64
