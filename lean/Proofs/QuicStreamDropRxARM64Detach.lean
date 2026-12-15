import Proofs.QuicStreamDropRxARM64ReadNext

namespace Quic.StreamDropRx.ARM64

open Arm64 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)

def updateStore (s : State) : State := scalar (scalar (scalar (scalar s 11) 12) 13) 14

def updateStoreTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨pcAt p 44, 4, [(.write, headAddress p stream, 8)]⟩,
    ⟨pcAt p 48, 4, [(.write, nestedOffset p, 8)]⟩, ⟨pcAt p 52, 4, []⟩, ⟨pcAt p 56, 4, []⟩]

theorem arena_store (p : Buffers) (m : Memory) (valid : p.stateRegion.Valid)
    {off value : Nat} (fit : off + 8 ≤ p.extent) (small : value < 2^64) :
    stateBytes (bytes (m.write64 (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value))) p =
      (Write.mk off 8 value).apply (stateBytes (bytes m) p) := by
  let q : Quic.HeapAlloc.Registered.Buffers := ⟨0, p.state, 0, 0, 0, 0, p.extent⟩
  have formula := Quic.HeapAlloc.ARM64.state_write64_word (p := q) m off value valid fit small
  have relocated := Quic.HeapAlloc.Registered.relocate_writes (bytes m) q [⟨off, 8, value⟩]
  change stateBytes ((Quic.HeapAlloc.Registered.relocate q ⟨off, 8, value⟩).apply (bytes m)) p = _
    at relocated
  rw [show bytes (m.write64 (p.state + BitVec.ofNat 64 off) (BitVec.ofNat 64 value)) =
    (Quic.HeapAlloc.Registered.relocate q ⟨off, 8, value⟩).apply (bytes m) from formula]
  exact relocated

structure CallReady {os : OS} (a : Invocation os) (old ready : State) (off next : Nat) : Prop where
  steps : Steps (buffers a).entry (buffers a).heapEntry
    (updateStoreTrace (buffers a) (offsetWord (bytes a.initial.mem) (buffers a))) old ready
  pc : ready.pc = a.callee.actualEntry
  control : Control a ready
  arg0 : reg ready 0 = (buffers a).state
  arg1 : reg ready 1 = nestedOffset (buffers a)
  lr : reg ready 30 = (buffers a).entry + 60
  word : (ready.mem.read64 (reg ready 1)).toNat = off
  view : ∀ i < a.extent, stateBytes (bytes ready.mem) (buffers a) i =
    (Write.mk (StreamDropRx.headField (offsetWord (bytes a.initial.mem) (buffers a))) 8 next).apply
       (stateBytes (bytes old.mem) (buffers a)) i

private theorem save_kept {os : OS} {p : Buffers} (geo : Geometry os.profile p)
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

set_option maxHeartbeats 1600000 in
theorem store_next {os : OS} {load : Quic.Put24.Contract.Load os.profile} {a : Invocation os}
    {s : State} (entry : Loaded load a) (ctl : Control a s) (pc : s.pc = pcAt (buffers a) 44)
    (state : reg s 0 = (buffers a).state)
    (streamReg : reg s 9 = (buffers a).state +
      BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a)))
    {off next : Nat} (offSmall : off < 2^64) (nextSmall : next < 2^64)
    (head : reg s 10 = BitVec.ofNat 64 off) (tail : reg s 11 = BitVec.ofNat 64 next) :
    CallReady a s (updateStore s) off next := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let s11 := scalar s 11
  let s12 := scalar s11 12
  let s13 := scalar s12 13
  let s14 := scalar s13 14
  have img := ctl.image entry
  have sr : reg s 9 + 304 = headAddress p stream := by
    rw [streamReg]
    change p.state + BitVec.ofNat 64 stream + BitVec.ofNat 64 304 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have mem11 : s11.mem = s.mem.write64 (headAddress p stream) (BitVec.ofNat 64 next) := by
    change s.mem.write64 (reg s 9 + 304) (reg s 11) = _
    rw [sr, tail]
  have mem12 : s12.mem = s11.mem.write64 (nestedOffset p) (BitVec.ofNat 64 off) := by
    change s11.mem.write64 (s.sp + 32) (reg s 10) = _
    rw [ctl.sp, head]
    rfl
  have headFit := state_inside entry.geometry.stateValid (streamHeadFits a) (by decide : 0 < 8)
  have frame11 : MemoryFrame p.stateRegion.Contains s.mem s11.mem := by
    rw [mem11]
    exact MemoryFrame.word _ _ _ (fun j hj => offset_in entry.geometry.stateValid headFit hj)
  have frame12 : MemoryFrame (p.stackRead os.profile).Contains s11.mem s12.mem := by
    rw [mem12]
    exact stack_store entry.geometry _ 32 (by decide) _
  have m11 : MemoryFrame (allowed os p) a.initial.mem s11.mem :=
    ctl.memory.trans (frame11.weaken fun _ v => Or.inl v)
  have m12 : MemoryFrame (allowed os p) a.initial.mem s12.mem :=
    m11.trans (frame12.weaken fun _ v => Or.inr (by rwa [stackWrite_arm, ← stackRead_arm]))
  have image11 := m11.wrapper (show HasImage p.entry a.initial.mem by
    change HasImage a.caller.actualEntry a.initial.mem
    rw [entry.caller]
    exact entry.wrapperImage) (wrapper_outside entry.geometry)
  have image12 := m12.wrapper (show HasImage p.entry a.initial.mem by
    change HasImage a.caller.actualEntry a.initial.mem
    rw [entry.caller]
    exact entry.wrapperImage) (wrapper_outside entry.geometry)
  have grant11 : Grant s 11 := by
    change s.mem.canWrite (reg s 9 + 304) 8 = true
    rw [sr, ctl.memory.writeable]
    exact entry.writable _ _ (Or.inl headFit)
  have grant12 : Grant s11 12 := by
    change s.spAligned = true ∧ s11.mem.canWrite (s.sp + 32) 8 = true
    rw [ctl.sp, m11.writeable]
    refine ⟨spAligned_of_mod _ (ctl.sp.symm ▸ frame_mod entry.geometry entry.stackAligned),
      entry.writable _ _ (Or.inr ?_)⟩
    rw [stackWrite_arm, ← stackRead_arm]
    exact stack_inside entry.geometry (off := 32) (by decide) (by decide)
  have pc11 : s11.pc = pcAt p 48 := by
    change s.pc + 4 = _
    rw [pc]
    change p.entry + 44 + 4 = p.entry + 48
    bv_omega
  have pc12 : s12.pc = pcAt p 52 := by
    change s11.pc + 4 = _
    rw [pc11]
    change p.entry + 48 + 4 = p.entry + 52
    bv_omega
  have pc13 : s13.pc = pcAt p 56 := by
    change s12.pc + 4 = _
    rw [pc12]
    change p.entry + 52 + 4 = p.entry + 56
    bv_omega
  have pc14 : s14.pc = a.callee.actualEntry := by
    change s13.pc + 0xffffffffffff4598 = _
    rw [pc13, (actual_release entry).2.1]
    change a.caller.actualEntry + 56 + 0xffffffffffff4598 = _
    rw [entry.caller]
  have lr14 : reg s14 30 = p.entry + 60 := by
    change s13.pc + 4 = _
    rw [pc13]
    change p.entry + 56 + 4 = p.entry + 60
    bv_omega
  have arg1 : reg s14 1 = nestedOffset p := by
    change s.sp + 32 = _
    rw [ctl.sp]
    rfl
  have live11 : s11.status = .Running := ctl.live
  have live12 : s12.status = .Running := ctl.live
  have live13 : s13.status = .Running := ctl.live
  have reached : Steps p.entry p.heapEntry (updateStoreTrace p stream) s s14 := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨11, by decide⟩ img ctl.live pc grant11
      (scalarStep (s := s11) ⟨12, by decide⟩ image11 live11 pc11 grant12
        (scalarStep (s := s12) ⟨13, by decide⟩ image12 live12 pc12 trivial
          (scalarStep (s := s13) ⟨14, by decide⟩ image12 live13 pc13 trivial (.stop s14))))
    have o11 : observe p.entry 11 s = ⟨pcAt p 44, 4, [(.write, headAddress p stream, 8)]⟩ := by
      unfold observe
      rw [sr]
      rfl
    have o12 : observe p.entry 12 s11 = ⟨pcAt p 48, 4, [(.write, nestedOffset p, 8)]⟩ := by
      change Event.mk (pcAt p 48) 4 [(.write, s.sp + 32, 8)] = _
      rw [ctl.sp]
      rfl
    change Steps p.entry p.heapEntry (observe p.entry 11 s :: observe p.entry 12 s11 ::
      observe p.entry 13 s12 :: observe p.entry 14 s13 :: []) s s14 at exec
    rw [o11, o12] at exec
    exact exec
  have keepRegs : ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 →
      s14.regs.read j = a.initial.regs.read j := by
    intro j hi n29 n30
    have n1 : j ≠ 1#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
    change ((s.regs.write 1 (s.sp + 32)).write 30 (s13.pc + 4)).read j = _
    have old := ctl.regs j hi n29 n30
    simp [RegFile.read, RegFile.write, n1, n30] at old ⊢
    exact old
  have saved : Saved p a.initial stream s12.mem := by
    rw [mem12]
    exact save_kept entry.geometry ctl.saved frame11 _
  have word : (s14.mem.read64 (reg s14 1)).toNat = off := by
    change (s12.mem.read64 (reg s14 1)).toNat = _
    rw [arg1, mem12]
    have haveWord := stack_written entry.geometry s11.mem 32 (by decide) (BitVec.ofNat 64 off)
    change (s11.mem.write64 (nestedOffset p) (BitVec.ofNat 64 off)).read64 (nestedOffset p) = _ at haveWord
    rw [haveWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offSmall]
  have stepView := frame12.state entry.geometry.stateValid
    (fun v inside stack => entry.geometry.stateApart _ List.mem_cons_self _ inside stack)
  have arena := arena_store p s.mem entry.geometry.stateValid (streamHeadFits a) nextSmall
  change CallReady a s s14 off next
  refine ⟨reached, pc14, ⟨ctl.sp, ctl.live, ctl.vregs, ctl.fp, keepRegs, m12, saved⟩,
    state, arg1, lr14, word, ?_⟩
  intro i hi
  change stateBytes (bytes s12.mem) p i = _
  rw [stepView i hi, mem11]
  exact congrFun arena i

end Quic.StreamDropRx.ARM64
