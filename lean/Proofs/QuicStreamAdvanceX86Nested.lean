import Proofs.QuicStreamAdvanceX86LoopState
import Proofs.QuicHeapFreeX86

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapAlloc (Heap)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapFree.Registered (inside returnPC Leases Linked)
open Quic.Put24.Contract (Load)

abbrev HInvocation := Quic.HeapFree.X86_64.Invocation

def nestedOffset (p : Buffers) : Address := frame p + 24

def nestedInvocation {os : OS} (a : Invocation os) (s : Cpu)
    (h : Heap (fun i => bytes s.mem (s.regs.rdi.toNat+i)) a.extent) : HInvocation :=
  ⟨s, a.extent, h, a.readable, a.writable, a.executable⟩

private theorem contains_within {r : Region} {a v : Address} {w : Nat} (sub : inside r a w)
    (here : (Region.mk a w).Contains v) : r.Contains v :=
  ⟨Nat.le_trans sub.1 here.1, Nat.lt_of_lt_of_le here.2 sub.2⟩

theorem release_text {m : Mem} {base : Address} (image : readsImage m.read base x86Image) :
    readsImage m.read (base + 163) [0xe8, 0xd8, 0x41, 0xff, 0xff, 0xeb, 0xb9] := by
  intro i fit
  have fit' : 163+i < x86Image.length := by
    change i < 7 at fit
    change 163+i < 202
    omega
  have location : base + 163 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (163+i) := by
    rw [BitVec.ofNat_add]; bv_omega
  rw [location, image _ fit']
  have checked : ∀ k : Fin 7,
      x86Image[163+k.val]!.toBitVec = ([0xe8, 0xd8, 0x41, 0xff, 0xff, 0xeb, 0xb9] : List UInt8)[k.val]!.toBitVec :=
    by decide +kernel
  simpa only [getElem!_pos, fit', fit] using checked ⟨i, fit⟩

theorem nestedLink {os : OS} {a : Invocation os} {l : Load os.profile}
    (entry : Loaded l a) {s : Cpu} (image : readsImage s.mem.read l.actualEntry x86Image)
    (arg0 : s.regs.rdi = (buffers a).state) (arg1 : s.regs.rsi = nestedOffset (buffers a))
    (ret : s.mem.readSize .q s.regs.rsp = l.actualEntry + 168)
    (h : Heap (fun i => bytes s.mem (s.regs.rdi.toNat+i)) a.extent) :
    Linked a.callee (Quic.HeapFree.X86_64.buffers a.callee.actualEntry
      (nestedInvocation a s h)) s.mem.read := by
  let p := buffers a
  let edge := (linkMap os.profile).release
  have member : (⟨(linkMap os.profile).heapEntry, edge.site, edge.call, edge.next⟩ :
      Quic.HeapFree.Registered.Edge) ∈ Quic.HeapFree.Registered.edges os.profile := by
    cases os <;> simp [OS.profile, Quic.StreamDropRx.X86_64.OS.profile, edge, linkMap, Quic.HeapFree.Registered.edges]
  have e := actual_release entry
  have pEntry : p.entry = l.actualEntry := by simp [p, buffers, entry.caller]
  have sub : inside (p.code os.profile) a.callee.actualCall 7 := by
    rw [e.1, ← pEntry]
    apply inside_offset entry.geometry.codeValid (d := 163)
    · change 163 + 7 ≤ (p.code os.profile).size
      rw [code_size]
      decide
    · decide
  have text : edge.call ++ edge.next = [0xe8, 0xd8, 0x41, 0xff, 0xff, 0xeb, 0xb9] := by
    cases os <;> rfl
  have region (v : Address) (here : (Region.mk a.callee.actualCall (edge.call ++ edge.next).length).Contains v) :
      (p.code os.profile).Contains v := by
    rw [text] at here
    exact contains_within sub here
  refine ⟨_, member, entry.link.1, entry.link.2.1, ret.trans e.2.2.symm, ?_, ?_, ?_, ?_⟩
  · change (Region.mk a.callee.actualCall (edge.call ++ edge.next).length).Valid
    rw [text]
    exact Nat.le_trans sub.2 entry.geometry.codeValid
  · intro v yes here
    change (Region.mk s.regs.rdi a.extent).Contains v at yes
    rw [arg0] at yes
    exact entry.geometry.stateApart _ (by simp [p]) v yes (region v here)
  · intro v yes here
    change (Region.mk s.regs.rsi 8).Contains v at yes
    rw [arg1] at yes
    have fit : inside (p.stackRead os.profile) (nestedOffset p) 8 :=
      stack_inside entry.geometry (off := 24) (by decide) (by decide)
    exact entry.geometry.stackApart _ (by simp [p]) v (contains_within fit yes) (region v here)
  · change readsImage s.mem.read a.callee.actualCall (edge.call ++ edge.next)
    rw [e.1, text]
    exact release_text image

theorem nestedLeases {os : OS} {a : Invocation os} {l : Load os.profile}
    (entry : Loaded l a) {s : Cpu}
    (arg0 : s.regs.rdi = (buffers a).state) (arg1 : s.regs.rsi = nestedOffset (buffers a))
    (stack : s.regs.rsp = frame (buffers a))
    (ret : s.mem.readSize .q s.regs.rsp = l.actualEntry + 168)
    (h : Heap (fun i => bytes s.mem (s.regs.rdi.toNat+i)) a.extent) :
    Leases (Quic.HeapFree.X86_64.buffers a.callee.actualEntry (nestedInvocation a s h))
      Quic.HeapFree.X86_64.image.length 8 := by
  let p := buffers a
  let q := Quic.HeapFree.X86_64.buffers a.callee.actualEntry (nestedInvocation a s h)
  have geo : Geometry os.profile p := entry.geometry
  have code : (Region.mk q.entry Quic.HeapFree.X86_64.image.length) = p.callee os.profile := by
    change Region.mk p.heapEntry 208 = Region.mk p.heapEntry (p.callee os.profile).size
    rw [callee_size]
  have state : q.stateRegion = p.stateRegion := by
    change Region.mk s.regs.rdi a.extent = Region.mk p.state a.extent
    rw [arg0]
  have fit0 : inside (p.stackRead os.profile) q.stack 8 := by
    change inside _ s.regs.rsp 8
    rw [stack]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      stack_inside geo (off := 0) (width := 8) (by decide) (by decide)
  have fit1 : inside (p.stackRead os.profile) q.offset 8 := by
    change inside _ s.regs.rsi 8
    rw [arg1]
    exact stack_inside geo (off := 24) (by decide) (by decide)
  have offNat : (nestedOffset p).toNat = (frame p).toNat + 24 := by
    have valid := geo.stackValid
    rw [stackRead_x86] at valid
    exact offset_nat valid (d := 24) (w := 8) (by change 24 + 8 ≤ 56; decide) (by decide)
  have returnOut : ¬ (p.callee os.profile).Contains q.continuation := by
    change ¬ (p.callee os.profile).Contains (s.mem.readSize .q s.regs.rsp)
    rw [ret, ← show p.entry = l.actualEntry by simp [p, buffers, entry.caller]]
    exact fun here => geo.codeApart _ (address_inside p.entry geo.codeValid (off := 168)
      (by change 168 < (p.code os.profile).size; rw [code_size]; decide)) here
  refine ⟨?_, ?_, ?_, ?_, code ▸ returnOut⟩
  · intro r m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · rw [state]; exact geo.stateValid
    · exact Nat.le_trans fit1.2 geo.stackValid
    · rw [code]; exact geo.heapCodeValid
    · exact Nat.le_trans fit0.2 geo.stackValid
  · intro v m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · change s.regs.rdi.toNat % 8 = 0
      rw [arg0]
      exact geo.aligned.1
    · change s.regs.rsi.toNat % 8 = 0
      rw [arg1, offNat]
      have aligned := frame_mod geo entry.stackAligned
      omega
  · intro r m v hs hr
    rw [state] at hs
    have sa := geo.stateApart (p.stackRead os.profile) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    · exact sa v hs (contains_within fit1 hr)
    · rw [code] at hr
      exact geo.stateApart (p.callee os.profile) (by simp) v hs hr
    · exact sa v hs (contains_within fit0 hr)
  · intro r m v hs hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · rw [code] at hr
      exact geo.stackApart (p.callee os.profile) (by simp) v (contains_within fit1 hs) hr
    · change s.regs.rsp.toNat ≤ v.toNat ∧ v.toNat < s.regs.rsp.toNat + 8 at hr
      change s.regs.rsi.toNat ≤ v.toNat ∧ v.toNat < s.regs.rsi.toNat + 8 at hs
      rw [stack] at hr
      rw [arg1, offNat] at hs
      change (frame p).toNat ≤ v.toNat ∧ v.toNat < (frame p).toNat + 8 at hr
      omega

theorem nestedEntry {os : OS} {a : Invocation os} {l : Load os.profile}
    (entry : Loaded l a) {s : Cpu}
    (pc : s.rip = a.callee.actualEntry) (live : s.ms = none)
    (stack : s.regs.rsp = frame (buffers a))
    (arg0 : s.regs.rdi = (buffers a).state) (arg1 : s.regs.rsi = nestedOffset (buffers a))
    (ret : s.mem.readSize .q s.regs.rsp = l.actualEntry + 168)
    (wImage : readsImage s.mem.read l.actualEntry x86Image)
    (cImage : Quic.HeapFree.X86_64.HasImage a.callee.actualEntry s.mem)
    (df : s.flags.df = false)
    (h : Heap (fun i => bytes s.mem (s.regs.rdi.toNat+i)) a.extent)
    {off : Nat} {b : Quic.HeapAlloc.Block}
    (word : (s.mem.readSize .q s.regs.rsi).toNat = off)
    (owned : Quic.HeapFree.allocatedBlock h off = some b) :
    Quic.HeapFree.X86_64.LoadedEntry a.callee (nestedInvocation a s h) := by
  let p := buffers a
  let q := Quic.HeapFree.X86_64.buffers a.callee.actualEntry (nestedInvocation a s h)
  have geo : Geometry os.profile p := entry.geometry
  have leases := nestedLeases entry arg0 arg1 stack ret h
  have state : q.stateRegion = p.stateRegion := by
    change Region.mk s.regs.rdi a.extent = Region.mk p.state a.extent
    rw [arg0]
  have fit0 : inside (p.stackRead os.profile) q.stack 8 := by
    change inside _ s.regs.rsp 8
    rw [stack]
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      stack_inside geo (off := 0) (width := 8) (by decide) (by decide)
  have fit1 : inside (p.stackRead os.profile) q.offset 8 := by
    change inside _ s.regs.rsi 8
    rw [arg1]
    exact stack_inside geo (off := 24) (by decide) (by decide)
  have code (i : Nat) (hi : i < Quic.HeapFree.X86_64.image.length) :
      a.executable (addr a.callee.actualEntry i) ∧ canonical (addr a.callee.actualEntry i) = true :=
    entry.codeExecutable _ (.inr (address_inside p.heapEntry geo.heapCodeValid (by
      change i < (p.callee os.profile).size
      rwa [callee_size])))
  refine ⟨pc, live, cImage, nestedLink entry wImage arg0 arg1 ret h, leases, ?_,
    ?_, ?_, df, stack.symm ▸ frame_mod geo entry.stackAligned,
    fun i yes => (code i yes).1, fun i site => (code i (Quic.HeapFree.X86_64.site_bound site)).2, ?_⟩
  · have value : Quic.HeapFree.Registered.offsetWord (bytes s.mem) q = off := by
      exact (Quic.HeapFree.X86_64.le64 _ _ (Nat.le_trans fit1.2 geo.stackValid)).trans word
    change Quic.HeapFree.Registered.validOffset (bytes s.mem) q h
    unfold Quic.HeapFree.Registered.validOffset
    rw [value]
    exact Or.inr ⟨b, owned⟩
  · rintro v (hs | ho | hk)
    · exact entry.readable _ (.inl (state ▸ hs))
    · exact entry.readable _ (.inr (.inr (contains_within fit1 ho)))
    · exact entry.readable _ (.inr (.inr (contains_within fit0 hk)))
  · intro v hs
    exact entry.writable _ (.inl (state ▸ hs))
  · have actual := (actual_release entry).2.2
    have pEntry : p.entry = l.actualEntry := by simp [p, buffers, entry.caller]
    rw [actual, ← pEntry]
    exact canonical_code entry 168 (by decide)

end Quic.StreamAdvance.X86_64
