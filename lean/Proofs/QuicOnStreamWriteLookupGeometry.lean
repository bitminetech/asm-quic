import Proofs.QuicOnStreamWriteFrame

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

variable {p : Profile} {b : Buffers}

def loan (b : Buffers) (p : Profile) : Lookup.Loan :=
  ⟨Readable p b, Writable p b, Readable p b, Executable p b, []⟩

theorem lookup_window (b : Buffers) (p : Profile) :
    let e := lookupSite p
    let d := callOffset p .lookup - e.prefixBytes.length
    ((b.lookupBuffers p).incoming p e).base = b.entry + BitVec.ofNat 64 d ∧
    d + e.window.length ≤ (fetchImage p).length ∧ 0 < e.window.length ∧
    ((fetchImage p).drop d).take e.window.length = e.window := by
  dsimp only
  have le : (lookupSite p).prefixBytes.length ≤ callOffset p .lookup := by cases p <;> decide +kernel
  refine ⟨?_, by cases p <;> decide +kernel⟩
  have eq : (b.lookupBuffers p).ret = b.entry +
      BitVec.ofNat 64 (callOffset p .lookup + p.callLength) := by cases p <;> rfl
  unfold Lookup.Buffers.incoming
  simp only [eq, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  have split := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel le)
  rw [BitVec.ofNat_add] at split
  rw [← split, ← BitVec.add_assoc, BitVec.add_sub_cancel]

def remainder (b : Buffers) (p : Profile) :=
  [(b.lookupBuffers p).code p .stream, (b.lookupBuffers p).callee p,
    b.allocCode p, b.copyCode p, (b.resetBuffers p).code p] ++
  StreamResetLocal.Registered.images p (b.resetBuffers p)

theorem Geometry.resumeInside (g : Geometry p b) (k : Callee) :
    (b.code p).Contains (b.entry + BitVec.ofNat 64 (callOffset p k + p.callLength)) :=
  g.site (d := callOffset p k + p.callLength) (by
    change _ < (fetchImage p).length
    cases p <;> cases k <;> decide +kernel)

namespace Geometry

variable (g : Geometry p b)
include g

theorem handle (room : 32 ≤ b.eventSize) : inside b.input (b.event + 16) 8 :=
  inside_offset g.event (d := 16) (by change 16 + 8 ≤ b.eventSize; omega) (by decide)

theorem handleAlign (room : 32 ≤ b.eventSize) : (b.event + 16).toNat % 8 = 0 := by
  have eq : (b.event + 16).toNat = b.event.toNat + 16 :=
    offset_nat g.event (d := 16) (w := 8) (by change 16 + 8 ≤ b.eventSize; omega) (by decide)
  rw [eq]
  have := g.eventAlign
  omega

theorem outputFit : inside (b.scratch p) (b.locator p) 8 := by
  have := g.locator.1
  unfold inside at *
  omega

theorem lookupFrame : inside (b.scratch p) (b.lookupBuffers p).low (Lookup.owned p) := by
  have := g.lookupStack.1
  unfold inside at *
  omega

theorem lookupReturn : (b.code p).Contains (b.lookupBuffers p).ret := by
  have ok := g.resumeInside .lookup
  cases p <;> exact ok

theorem lookupWindow :
    inside (b.code p) ((b.lookupBuffers p).incoming p (lookupSite p)).base (lookupSite p).window.length := by
  obtain ⟨eq, fit, pos, _⟩ := lookup_window b p
  rw [eq]
  exact inside_offset g.code fit pos

theorem textRange {r : Region} (mem : r ∈ [(b.lookupBuffers p).incoming p (lookupSite p),
    (b.lookupBuffers p).code p .stream,(b.lookupBuffers p).callee p]) :
    ∃ region ∈ b.images p, inside region r.base r.size := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact ⟨b.code p, by simp [Buffers.images], g.lookupWindow⟩
  · exact ⟨(b.lookupBuffers p).code p .stream, by simp [Buffers.images], by simp [inside]⟩
  · exact ⟨(b.lookupBuffers p).callee p, by simp [Buffers.images], by simp [inside]⟩

theorem lookupGeo (room : 32 ≤ b.eventSize) : Lookup.Valid p .stream (b.lookupBuffers p) (lookupSite p) (loan b p) := by
  have stack := inStack g.lookupStack.1
  have result := inStack g.outputFit
  have state : b.arena.Disjoint (b.stack p) := g.stateApart (by simp)
  have event : b.input.Disjoint (b.stack p) := g.eventApart (by simp)
  have rest := g.lookupStack.2
  have pair : (b.code p :: remainder b p).Pairwise Region.Disjoint := g.images_apart
  have code := (List.pairwise_cons.mp pair).1
  refine ⟨⟨g.handleAlign room, g.locator.2.2, rest.2⟩, subvalid g.event (g.handle room),
    subvalid g.stack result, subvalid g.stack stack, ?_, ?_, ⟨?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [rest.1]; exact BitVec.isLt _
  · exact fun v h k => g.eventApart List.mem_cons_self v (submem (g.handle room) k) h
  · exact fun v h k => state v k (submem stack h)
  · exact fun v h k => event v (submem (g.handle room) k) (submem stack h)
  · exact fun v h k => state v k (submem result h)
  · exact fun v h k => event v (submem (g.handle room) k) (submem result h)
  · intro v h k
    have top : v.toNat < (b.lookupBuffers p).low.toNat + (Lookup.owned p + p.stack) := k.2
    have bottom : (b.locator p).toNat ≤ v.toNat := h.1
    have := g.locator.2.1
    have := g.child_nat
    have := g.fp_nat
    have := g.below
    unfold writable at *
    omega
  · intro r hr
    obtain ⟨region, member, fit⟩ := g.textRange hr
    have sub : ∀ v, r.Contains v → region.Contains v := fun _ h => submem fit h
    exact ⟨subvalid (g.executable member) fit,
      fun v hv k => g.stateApart (r := region) (by simp [member]) v hv (sub v k),
      fun v hv k => g.eventApart (r := region) (by simp [member]) v (submem (g.handle room) hv) (sub v k),
      fun v hv k => g.stackApart member v (submem result hv) (sub v k),
      fun v hv k => g.stackApart member v (submem stack hv) (sub v k),
      fun v hv => ⟨region, member, sub v hv⟩⟩
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp pair).2).1 _ List.mem_cons_self
  · exact code _ List.mem_cons_self _ g.lookupReturn
  · exact code _ (List.mem_cons_of_mem _ List.mem_cons_self) _ g.lookupReturn
  · intro r hr v hv
    suffices ok : Readable p b v from ⟨ok, ok⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl
    · exact .inr (.inl hv)
    · exact .inl (submem (g.handle room) hv)
    · exact .inr (.inr (submem stack hv))
  · intro r hr v hv
    suffices ok : (b.scratch p).Contains v from
      ⟨.inr ok, .inr (.inr (submem (scratchStack p b) ok))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl
    · exact submem g.outputFit hv
    · exact submem g.lookupFrame hv
  · simp [loan]

end Geometry

end Quic.OnStreamWrite.Registered
