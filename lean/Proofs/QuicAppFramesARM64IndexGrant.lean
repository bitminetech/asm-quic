import Proofs.QuicAppFramesARM64IndexLive
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {x : Slot}

theorem lookupExtent (os : OS) (b : Buffers) :
    indexText os.profile b = ⟨b.child .index,32⟩ := by cases os <;> rfl

theorem AtLookup.text (h : AtLookup a m x s) (e : Loaded l a) (z : IndexImage a) :
    StreamAt.ARM64.HasImage (a.b.child .index) s.mem := by
  intro i
  obtain ⟨aligned,exec,eq⟩ := z.image i
  refine ⟨aligned,(Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans exec,
    (Quic.StreamAdvance.ARM64.MemoryFrame.read32 h.frame _ ?_).trans eq⟩
  intro j hj
  apply z.text.protected e.geometry
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have len : i.val < 8 := i.isLt
  exact offset_in z.text.valid (by rw [lookupExtent];exact includes (Nat.le_refl 32))
    (d := 4*i.val+j) (by omega)

theorem AtLookup.granted (h : AtLookup a m x s) (e : Loaded l a) (z : IndexImage a)
    (hx : x ∈ a.b.slots) (val : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table) :
    IndexLoaded os (a.calls (indexSite os.profile)) s := by
  have g := e.geometry
  have code := z.text.valid
  have apart := indexCode g z.text
  rw [lookupExtent] at code apart
  have target := indexTarget e.located
  have ret : resume a.b .lookup = continuation (a.calls (indexSite os.profile)) := resume_eq e _
  rw [continuation,show os.profile.callLength = 4 by cases os <;> rfl] at ret
  have table := indexTable g
  have inp := indexIn g
  have out := indexOut g
  have src := indexArena g
  have cv : (Region.mk (a.calls (indexSite os.profile)).actualEntry 32).Valid := by rw [target];exact code
  have op := h.output
  have ip := h.input
  have tp := h.table
  have arena := h.arena
  change StreamAt.ARM64.outputPtr s = _ at op
  change StreamAt.ARM64.indexPtr s = _ at ip
  change StreamAt.ARM64.tablePtr s = _ at tp
  change s.readReg64 (.gpr 27) = _ at arena
  have layout : ∃ layout : StreamAt.Layout (StreamAt.ARM64.input s).table (StreamAt.ARM64.input s).index,
      layout.stateBase = s.readReg64 (.gpr 27) ∧
      StreamAt.ARM64.tablePtr s = layout.stateBase + BitVec.ofNat 64 StreamAt.metadataOffset ∧
      (Region.mk (StreamAt.ARM64.outputPtr s) 8).Disjoint ⟨layout.stateBase,layout.stateSize⟩ := by
    unfold StreamAt.ARM64.input
    rw [tp,ip,op,arena]
    exact indexLayout g hx (h.values e val).1 (h.values e val).2
  have away : ∀ i j, i < 32 → j < 8 →
      (a.calls (indexSite os.profile)).actualEntry + BitVec.ofNat 64 i ≠
        StreamAt.ARM64.outputPtr s + BitVec.ofNat 64 j := by
    rw [target,op]
    exact addrDistinct code (subvalid g.scratch out) (fun v hv ho => apart v ho hv)
  have image := h.text e z
  rw [← target] at image
  have tableAway : (Region.mk (indexOutput os.profile a.b) 8).Disjoint ⟨tablePtr a.b,8⟩ :=
    fun v hv ht => src v hv (submem table ht)
  have st : os.profile.stack = 0 := by cases os <;> rfl
  have stack := g.nested_aligned
  change (childSP os.profile a.b).toNat % 16 = _ at stack
  rw [st] at stack
  have sp : s.sp = a.b.fp os.profile := by rw [h.sp,childSP,st];simp
  have link : StreamAt.Registered.LinkedCall os.profile (a.calls (indexSite os.profile))
      s.mem.read8 (fun v n => s.mem.canExec v n = true) (StreamAt.ARM64.outputPtr s) s.sp := by
    rw [op,sp]
    apply indexLink g e.incoming.1 e.located e.link (Framed.text e h.frame).linked
    intro v n ok
    exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ ok)
  have live := h.link.trans ret
  change s.readReg64 (.gpr 30) = _ at live
  cases os <;> exact ⟨h.live,image,h.pc.trans target.symm,layout,live,
    by rw [tp];exact indexTableAlign g,by rw [ip];exact indexInAlign g,
    by rw [op];exact indexOutAlign g,by rw [sp];exact g.fp_aligned,
    by rw [tp];exact subvalid g.state table,by rw [ip];exact subvalid g.scratch inp,
    by rw [op];exact subvalid g.scratch out,cv,
    by rw [tp];exact h.frame.read e _ _ (.inl table),
    by rw [ip];exact h.frame.read e _ _ (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) inp)))),
    by rw [op];exact h.frame.write e _ _ (.inr (.inr (.inr (.inr out)))),
    by rw [op,tp];exact tableAway,by rw [op,ip];exact indexSeparate g,away,link⟩

end Quic.AppFrames.ARM64
