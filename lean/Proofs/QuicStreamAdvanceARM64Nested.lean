import Proofs.QuicStreamAdvanceARM64Geometry
import Proofs.QuicHeapFreeARM64

namespace Quic.StreamAdvance.ARM64

open Arm64 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapAlloc (Heap)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.HeapFree.Registered (inside returnPC)
open Quic.Put24.Contract (Load)

abbrev HInvocation := Quic.HeapFree.ARM64.Invocation

private theorem unlink_word (a b c d : BitVec 8) (w : BitVec 32)
    (h : d ++ c ++ b ++ a = w) :
    a = w.extractLsb' 0 8 ∧ b = w.extractLsb' 8 8 ∧
    c = w.extractLsb' 16 8 ∧ d = w.extractLsb' 24 8 := by
  subst w
  refine ⟨BitVec.extractLsb'_append_eq_right.symm, ?_, ?_, ?_⟩
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 8)]
    exact BitVec.extractLsb'_append_eq_right.symm
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16),
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 16 - 8)]
    exact BitVec.extractLsb'_append_eq_right.symm
  · rw [BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24),
      BitVec.extractLsb'_append_eq_of_le (by decide : 8 ≤ 24 - 8)]
    exact BitVec.extractLsb'_append_eq_left.symm

theorem release_text {m : Memory} {base : Address} (image : HasImage base m) :
    readsImage m.read8 (base + 156) [0xf9, 0xd0, 0xff, 0x97, 0xed, 0xff, 0xff, 0x17] := by
  have call := (image ⟨39, by decide⟩).2.2
  have ret := (image ⟨40, by decide⟩).2.2
  change m.read32 (base + 156) = 0x97ffd0f9 at call
  change m.read32 (base + 160) = 0x17ffffed at ret
  have read (off : Address) (w : BitVec 32) (h : m.read32 (base + off) = w) :=
    unlink_word (m.read8 (base + off + 0#64)) (m.read8 (base + off + 1#64))
      (m.read8 (base + off + 2#64)) (m.read8 (base + off + 3#64)) w h
  obtain ⟨c0,c1,c2,c3⟩ := read 156 _ call
  obtain ⟨u0,u1,u2,u3⟩ := read 160 _ ret
  intro i fit
  change i < 8 at fit
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · change m.read8 (base + 156 + 4) = _
    rw [show base + 156 + 4 = base + 160 + 0#64 by bv_omega]
    exact u0
  · change m.read8 (base + 156 + 5) = _
    rw [show base + 156 + 5 = base + 160 + 1#64 by bv_omega]
    exact u1
  · change m.read8 (base + 156 + 6) = _
    rw [show base + 156 + 6 = base + 160 + 2#64 by bv_omega]
    exact u2
  · change m.read8 (base + 156 + 7) = _
    rw [show base + 156 + 7 = base + 160 + 3#64 by bv_omega]
    exact u3

def nestedOffset (p : Buffers) : Address := frame p + 32

theorem nestedLink {os : OS} {a : Invocation os} {load : Load os.profile}
    (entry : Loaded load a) {s : State} (image : HasImage load.actualEntry s.mem)
    (arg0 : reg s 0 = (buffers a).state) (arg1 : reg s 1 = nestedOffset (buffers a))
    (lr : reg s 30 = load.actualEntry + 160)
    (h : Heap (fun i => bytes s.mem ((reg s 0).toNat + i)) a.extent) :
    Quic.HeapFree.Registered.Linked a.callee (Quic.HeapFree.ARM64.buffers a.callee.actualEntry
      ⟨s, a.extent, h⟩) s.mem.read8 := by
  let p := buffers a
  let edge := (linkMap os.profile).release
  have members : (⟨(linkMap os.profile).heapEntry, edge.site, edge.call, edge.next⟩ :
      Quic.HeapFree.Registered.Edge) ∈ Quic.HeapFree.Registered.edges os.profile := by
    cases os <;> simp [OS.profile, Quic.StreamDropRx.ARM64.OS.profile, edge, linkMap, Quic.HeapFree.Registered.edges]
  have eqCall := (actual_release entry).1
  have callerId : p.entry = load.actualEntry := by change a.caller.actualEntry = _; rw [entry.caller]
  have valid := entry.geometry.codeValid
  have codeLen := code_size os p
  have len : (edge.call ++ edge.next).length = 8 := by cases os <;> rfl
  have sub : inside (p.code os.profile) a.callee.actualCall 8 := by
    rw [eqCall, ← callerId]
    apply Quic.HeapAlloc.Registered.inside_offset valid (d := 156)
    · change 156 + 8 ≤ (p.code os.profile).size
      rw [codeLen]
      decide
    · decide
  refine ⟨_, members, entry.link.1, entry.link.2.1, lr.trans (actual_release entry).2.2.symm,
    ?_, ?_, ?_, ?_⟩
  · change (Region.mk a.callee.actualCall (edge.call ++ edge.next).length).Valid
    rw [len]
    exact Nat.le_trans sub.2 valid
  · change (Region.mk (reg s 0) a.extent).Disjoint
      (Region.mk a.callee.actualCall (edge.call ++ edge.next).length)
    rw [arg0, len]
    intro v hs hc
    have fit : (p.code os.profile).Contains v := by
      change a.callee.actualCall.toNat ≤ v.toNat ∧ v.toNat < a.callee.actualCall.toNat + 8 at hc
      exact ⟨by exact Nat.le_trans sub.1 hc.1, by exact Nat.lt_of_lt_of_le hc.2 sub.2⟩
    exact entry.geometry.stateApart (p.code os.profile) (by simp [p]) v hs fit
  · change (Region.mk (reg s 1) 8).Disjoint
      (Region.mk a.callee.actualCall (edge.call ++ edge.next).length)
    rw [arg1, len]
    intro v hs hc
    have fit : (p.code os.profile).Contains v := by
      change a.callee.actualCall.toNat ≤ v.toNat ∧ v.toNat < a.callee.actualCall.toNat + 8 at hc
      exact ⟨by exact Nat.le_trans sub.1 hc.1, by exact Nat.lt_of_lt_of_le hc.2 sub.2⟩
    have stack := stack_inside entry.geometry (off := 32) (width := 8) (by decide) (by decide)
    have contained : (p.stackRead os.profile).Contains v :=
      ⟨Nat.le_trans stack.1 hs.1, Nat.lt_of_lt_of_le hs.2 stack.2⟩
    exact entry.geometry.stackApart (p.code os.profile) (by simp [p]) v contained fit
  · change readsImage s.mem.read8 a.callee.actualCall (edge.call ++ edge.next)
    rw [eqCall]
    have text : edge.call ++ edge.next = [0xf9, 0xd0, 0xff, 0x97, 0xed, 0xff, 0xff, 0x17] := by
      cases os <;> rfl
    rw [text]
    exact release_text image

theorem nestedLeases {os : OS} {a : Invocation os} {load : Load os.profile}
    (entry : Loaded load a) {s : State}
    (arg0 : reg s 0 = (buffers a).state) (arg1 : reg s 1 = nestedOffset (buffers a))
    (lr : reg s 30 = load.actualEntry + 160)
    (h : Heap (fun i => bytes s.mem ((reg s 0).toNat + i)) a.extent) :
    Quic.HeapFree.Registered.Leases (Quic.HeapFree.ARM64.buffers a.callee.actualEntry
      ⟨s, a.extent, h⟩) Quic.HeapFree.ARM64.image.length 0 := by
  let p := buffers a
  let q := Quic.HeapFree.ARM64.buffers a.callee.actualEntry ⟨s, a.extent, h⟩
  have geo : Geometry os.profile p := entry.geometry
  have code : (Region.mk q.entry Quic.HeapFree.ARM64.image.length) = p.callee os.profile := by
    change Region.mk p.heapEntry 240 = _
    change Region.mk p.heapEntry 240 = Region.mk p.heapEntry (p.callee os.profile).size
    rw [callee_size]
  have state : q.stateRegion = p.stateRegion := by
    change Region.mk (reg s 0) a.extent = Region.mk p.state a.extent
    rw [arg0]
  have stackEnd := geo.stackValid
  rw [stackRead_arm] at stackEnd
  have offsetIn : inside (p.stackRead os.profile) (nestedOffset p) 8 :=
    stack_inside geo (off := 32) (by decide) (by decide)
  have offsetInside {v : Address} (mem : q.offsetRegion.Contains v) :
      (p.stackRead os.profile).Contains v := by
    change (reg s 1).toNat ≤ v.toNat ∧ v.toNat < (reg s 1).toNat + 8 at mem
    rw [arg1] at mem
    exact ⟨Nat.le_trans offsetIn.1 mem.1, Nat.lt_of_lt_of_le mem.2 offsetIn.2⟩
  have offNat : (nestedOffset p).toNat = (frame p).toNat + 32 := by
    have eq := offset_nat stackEnd (d := 32) (w := 8) (by change 32 + 8 ≤ 48; decide) (by decide)
    exact eq
  have outside : ¬ (p.callee os.profile).Contains (reg s 30) := by
    rw [lr, ← show p.entry = load.actualEntry by change a.caller.actualEntry = _; rw [entry.caller]]
    exact fun bad => geo.codeApart _ (address_inside p.entry geo.codeValid
      (off := 160) (by change 160 < (p.code os.profile).size; rw [code_size]; decide)) bad
  have zero {v : Address} (mem : (Region.mk q.stack 0).Contains v) : False := by
    change q.stack.toNat ≤ v.toNat ∧ v.toNat < q.stack.toNat + 0 at mem
    omega
  refine ⟨?_, ?_, ?_, ?_, code ▸ outside⟩
  · intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · rw [state]; exact geo.stateValid
    · change (reg s 1).toNat + 8 ≤ 2^64
      rw [arg1]
      exact Nat.le_trans offsetIn.2 geo.stackValid
    · rw [code]; exact geo.heapCodeValid
    · change s.sp.toNat + 0 ≤ 2^64
      have fit := s.sp.isLt
      omega
  · intro v member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change (reg s 0).toNat % 8 = 0
      rw [arg0]
      exact geo.aligned.1
    · change (reg s 1).toNat % 8 = 0
      rw [arg1, offNat]
      have aligned := frame_mod geo entry.stackAligned
      omega
  · intro r member v vState vr
    rw [state] at vState
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact geo.stateApart (p.stackRead os.profile) (by simp) v vState (offsetInside vr)
    · rw [code] at vr
      exact geo.stateApart (p.callee os.profile) (by simp) v vState vr
    · exact zero vr
  · intro r member v vOffset vr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rw [code] at vr
      exact geo.stackApart (p.callee os.profile) (by simp) v (offsetInside vOffset) vr
    · exact zero vr

theorem nestedEntry {os : OS} {a : Invocation os} {load : Load os.profile}
    (entry : Loaded load a) {s : State}
    (pc : s.pc = a.callee.actualEntry) (live : s.status = .Running)
    (stack : s.sp = frame (buffers a))
    (arg0 : reg s 0 = (buffers a).state) (arg1 : reg s 1 = nestedOffset (buffers a))
    (lr : reg s 30 = load.actualEntry + 160)
    (wImage : HasImage load.actualEntry s.mem)
    (cImage : Quic.HeapFree.ARM64.HasImage a.callee.actualEntry s.mem)
    (memory : MemoryFrame (fun v => (buffers a).stateRegion.Contains v ∨
      ((buffers a).stackWrite os.profile).Contains v) a.initial.mem s.mem)
    (h : Heap (fun i => bytes s.mem ((reg s 0).toNat + i)) a.extent)
    {off : Nat} {b : Quic.HeapAlloc.Block}
    (word : (s.mem.read64 (reg s 1)).toNat = off)
    (owned : Quic.HeapFree.allocatedBlock h off = some b) :
    Quic.HeapFree.ARM64.LoadedEntry a.callee ⟨s, a.extent, h⟩ := by
  let p := buffers a
  let q := Quic.HeapFree.ARM64.buffers a.callee.actualEntry ⟨s, a.extent, h⟩
  have geo : Geometry os.profile p := entry.geometry
  have leases := nestedLeases entry arg0 arg1 lr h
  have qState : q.stateRegion = p.stateRegion := by
    change Region.mk (reg s 0) a.extent = Region.mk p.state a.extent
    rw [arg0]
  have offInside : inside (p.stackRead os.profile) (reg s 1) 8 :=
    arg1.symm ▸ stack_inside geo (off := 32) (by decide) (by decide)
  have wordNat : Quic.HeapFree.Registered.offsetWord (bytes s.mem) q = off := by
    have fit : (reg s 1).toNat + 8 ≤ 2^64 := leases.valid q.offsetRegion (List.mem_cons_of_mem _ List.mem_cons_self)
    exact (Quic.HeapAlloc.ARM64.le64 _ _ fit).trans word
  refine ⟨pc, live, cImage, nestedLink entry wImage arg0 arg1 lr h, leases,
    ?_, stack.symm ▸ frame_mod geo entry.stackAligned, ?_, ?_⟩
  · change Quic.HeapFree.Registered.validOffset (bytes s.mem) q h
    unfold Quic.HeapFree.Registered.validOffset
    rw [wordNat]
    exact Or.inr ⟨b, owned⟩
  · intro v w fit
    apply memory.readable
    rcases fit with state | offset
    · exact entry.readable _ _ (Or.inl (qState ▸ state))
    · exact entry.readable _ _ (Or.inr (Or.inr
        ⟨Nat.le_trans offInside.1 offset.1, Nat.le_trans offset.2 offInside.2⟩))
  · intro v w fit
    rw [memory.writeable]
    exact entry.writable _ _ (Or.inl (qState ▸ fit))

end Quic.StreamAdvance.ARM64
