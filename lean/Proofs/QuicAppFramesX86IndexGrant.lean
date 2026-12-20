import Proofs.QuicAppFramesX86IndexLive
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {x : Slot}

theorem lookupExtent (os : OS) (b : Buffers) :
    indexText os.profile b = ⟨b.child .index,24⟩ := by cases os <;> rfl

theorem AtLookup.text (h : AtLookup a m x s) (e : Loaded l a) (z : IndexImage a) :
    StreamAt.X86_64.memoryImage (a.b.child .index) s.mem = StreamAt.Registered.image os.profile := by
  rw [← z.image]
  apply List.map_congr_left
  intro i hi
  have off : i < 24 := List.mem_range.mp hi
  have hit : (indexText os.profile a.b).Contains (a.b.child .index + BitVec.ofNat 64 i) :=
    offset_in z.text.valid (by rw [lookupExtent];exact includes (Nat.le_refl 24)) off
  exact congrArg UInt8.ofBitVec (h.frame _ (z.text.protected e.geometry hit))

theorem AtLookup.granted (h : AtLookup a m x s) (e : Loaded l a) (z : IndexImage a)
    (hx : x ∈ a.b.slots) (val : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table) :
    IndexLoaded os (a.calls (indexSite os.profile)) s := by
  have g := e.geometry
  have code := z.text.valid
  have apart := indexCode g z.text
  rw [lookupExtent] at code apart
  have target := indexTarget e.located
  have ret : resume a.b .lookup = continuation (a.calls (indexSite os.profile)) := resume_eq e _
  rw [continuation,show os.profile.callLength = 5 by cases os <;> rfl] at ret
  have table := indexTable g
  have inp := indexIn g
  have out := indexOut g
  have src := indexArena g
  have cv : (Region.mk (a.calls (indexSite os.profile)).actualEntry 24).Valid := by rw [target];exact code
  have op := h.output
  have ip := h.input
  have tp := h.table
  have arena := h.arena
  have sp := h.sp
  have layout : ∃ layout : StreamAt.Layout (StreamAt.X86_64.input s).table (StreamAt.X86_64.input s).index,
      layout.stateBase = s.regs.r15 ∧
      s.regs.rdi = layout.stateBase + BitVec.ofNat 64 StreamAt.metadataOffset ∧
      (Region.mk (s.regs.rdx) 8).Disjoint ⟨layout.stateBase,layout.stateSize⟩ := by
    unfold StreamAt.X86_64.input
    rw [tp,ip,op,arena]
    exact indexLayout g hx (h.values e val).1 (h.values e val).2
  have away : ∀ i j, i < 24 → j < 8 →
      (a.calls (indexSite os.profile)).actualEntry + BitVec.ofNat 64 i ≠
        s.regs.rdx + BitVec.ofNat 64 j := by
    rw [target,op]
    exact addrDistinct code (subvalid g.scratch out) (fun v hv ho => apart v ho hv)
  have image := h.text e z
  rw [← target] at image
  have tableAway : (Region.mk (indexOutput os.profile a.b) 8).Disjoint ⟨tablePtr a.b,8⟩ :=
    fun v hv ht => src v hv (submem table ht)
  have st : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.nested_aligned
  change (childSP os.profile a.b).toNat % 16 = _ at stack
  rw [st] at stack
  have top := refStack e
  have retSep : (Region.mk (childSP os.profile a.b) 8).Disjoint ⟨indexOutput os.profile a.b,8⟩ := by
    intro v hs ho
    have := g.below
    have := g.fp_nat
    simp only [Region.Contains,childSP,g.nested_sp,indexOutNat g] at hs ho
    unfold writable depth at *
    rw [st] at *
    omega
  have canon : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [h.link,resume]
    exact (e.executable _ (g.site (d := callOffset .lookup + 5) (by rw [size os];decide))).2
  have link : StreamAt.Registered.LinkedCall os.profile (a.calls (indexSite os.profile))
      s.mem.read (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) s.regs.rdx (s.regs.rsp+8) := by
    rw [op,sp,childSP,st,show BitVec.ofNat 64 8 = 8 from rfl,BitVec.sub_add_cancel]
    apply indexLink g e.incoming.1 e.located e.link
    · rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
      exact (Framed.text e h.frame).wrapper
    · exact fun _ _ hit _ hi => (e.executable _ (offset_in g.code hit hi)).1
  have rd : ∀ i < 8, a.readable (indexInput os.profile a.b + BitVec.ofNat 64 i) :=
    fun _ hi => (e.readable _ (.inr (.inr (.inr (submem (Geometry.scratchStack _ _) (offset_in g.scratch inp hi)))))).1
  have rs : ∀ i < 8, a.readable (childSP os.profile a.b + BitVec.ofNat 64 i) :=
    fun _ hi => (e.readable _ (.inr (.inr (.inr (submem (Geometry.scratchStack _ _) (offset_in g.scratch top hi)))))).1
  have exe : ∀ i < 24, a.executable ((a.calls (indexSite os.profile)).actualEntry + BitVec.ofNat 64 i) := by
    rw [target]
    exact fun _ hi => (z.executable _ (offset_in z.text.valid
      (by rw [lookupExtent];exact includes (Nat.le_refl 24)) hi)).1
  cases os <;> exact ⟨⟨a.readable,a.writable,a.executable,h.live,image,h.pc.trans target.symm,layout,
    h.link.trans ret,canon,by rw [tp];exact indexTableAlign g,by rw [ip];exact indexInAlign g,
    by rw [op];exact indexOutAlign g,by rw [sp];exact stack,h.direction,
    by rw [tp];exact subvalid g.state table,by rw [ip];exact subvalid g.scratch inp,
    by rw [op];exact subvalid g.scratch out,by rw [sp];exact subvalid g.scratch top,cv,
    by rw [tp];exact fun _ hi => (e.readable _ (.inl (offset_in g.state table hi))).1,
    by rw [ip];exact rd,by rw [op];exact fun _ hi => (e.writable _ (.inr (.inr (.inr (.inr (offset_in g.scratch out hi)))))).1,
    by rw [sp];exact rs,exe,by rw [op,tp];exact tableAway,by rw [op,ip];exact indexSeparate g,
    by rw [sp,op];exact addrDistinct (subvalid g.scratch top) (subvalid g.scratch out) retSep,away,link⟩⟩

end Quic.AppFrames.X86_64
