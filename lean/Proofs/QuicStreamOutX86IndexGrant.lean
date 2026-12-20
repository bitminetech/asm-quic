import Expected.QuicStreamOutX86IndexImage
import Proofs.QuicStreamOutIndexAccess
import Proofs.QuicStreamOutX86IndexLaunch


namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}


open Quic.HeapAlloc.Registered (offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (subvalid subinside)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

theorem LiveIndex.values (e : Loaded l a) (h : LiveIndex a s) :
    s.mem.readSize .q (tablePtr a.b) = BitVec.ofNat 64 a.b.table ∧
    s.mem.readSize .q (indexInput os.profile a.b) = BitVec.ofNat 64 a.b.streamOffset := by
  have g := e.geometry
  have tab : (tablePtr a.b).toNat + 8 ≤ 2^64 := subvalid g.state g.tableCell.1
  have arg : (indexInput os.profile a.b).toNat + 8 ≤ 2^64 := subvalid g.scratch g.indexCells.1
  have ofst : indexOffset os.profile = 32 := by cases os <;> rfl
  constructor
  · rw [read_word _ _ tab]
    exact h.bank.table g e.fields (read_word _ _ tab)
  · rw [read_word _ _ arg]
    rw [indexInput,ofst]
    exact h.bank.value 32 _ List.mem_cons_self

theorem indexTarget (e : Loaded l a) :
    a.b.child .index = (a.calls (indexSite os.profile)).actualEntry :=
  Call.lookup.target e.located

theorem grantIndex (e : Loaded l a) (img : IndexImage a) (h : LiveIndex a s) :
    indexGrant os a s := by
  have g := e.geometry
  have st : os.profile.stack = 8 := by cases os <;> rfl
  have width : StreamIndex.Registered.fetchExtent os.profile = 23 := by cases os <;> rfl
  have dest := indexTarget e
  have table : s.regs.rdi = tablePtr a.b := h.table
  have input : s.regs.rsi = indexInput os.profile a.b := h.input
  have output : s.regs.rdx = indexOutput os.profile a.b := h.output
  have arena : s.regs.r15 = a.b.arena := h.arena
  have sp : s.regs.rsp = childSP os.profile a.b := h.sp
  have stack : s.regs.rsp.toNat % 16 = 8 := by rw [sp,childSP,g.nested_aligned,st]
  have ret : s.mem.readSize .q s.regs.rsp =
      (a.calls (indexSite os.profile)).actualCall + 5 := by
    have r : resume a.b .lookup = continuation (a.calls (indexSite os.profile)) := resume_eq e _
    rw [continuation,show os.profile.callLength = 5 by cases os <;> rfl] at r
    exact h.returning.trans r
  have layout : ∃ layout : StreamIndex.Layout (StreamIndex.X86_64.input s).table (StreamIndex.X86_64.input s).index,
      layout.stream.stateBase = s.regs.r15 ∧
      s.regs.rdi = layout.stream.stateBase + BitVec.ofNat 64 Quic.StreamAt.metadataOffset ∧
      (Region.mk (s.regs.rdx) 8).Disjoint ⟨layout.stream.stateBase,layout.stream.stateSize⟩ := by
    unfold StreamIndex.X86_64.input
    rw [arena,table,input,output]
    exact g.indexLayout (h.values e).1 (h.values e).2
  have cv : (Region.mk (a.calls (indexSite os.profile)).actualEntry 23).Valid := by
    rw [← dest,← width];exact img.region.valid
  have away : ∀ i j, i < 23 → j < 8 →
      (a.calls (indexSite os.profile)).actualEntry + BitVec.ofNat 64 i ≠
        s.regs.rdx + BitVec.ofNat 64 j := by
    rw [← dest,output,← width]
    exact fun _ _ => g.indexImageApart img.region
  have text := h.frame.text e
  have witness : StreamIndex.Registered.LinkedCall os.profile (a.calls (indexSite os.profile))
      s.mem.read (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i))
      (s.regs.rsi) (s.regs.rdx) (s.regs.rsp + 8) := by
    rw [input,output,sp,childSP,st]
    rw [show BitVec.ofNat 64 8 = 8 from rfl,BitVec.sub_add_cancel]
    apply g.indexLink e.incoming.1 e.located e.link
    · have imgEq : fetchImage os.profile = x86Image := by cases os <;> rfl
      rw [imgEq];exact text.wrapper
    · intro v n hit i hi
      exact (e.executable _ (offset_in g.code hit hi)).1
  have code : StreamIndex.X86_64.memoryImage (a.calls (indexSite os.profile)).actualEntry s.mem =
      StreamIndex.Registered.image os.profile := by
    rw [← dest,← img.code]
    apply List.map_congr_left
    intro i hi
    have fit : i < StreamIndex.Registered.fetchExtent os.profile := by
      rw [width];exact List.mem_range.mp hi
    exact congrArg UInt8.ofBitVec (h.frame _ (g.indexImmutable img.region (regionByte img.region.valid fit)))
  have can : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [h.returning,resume]
    apply (e.executable _ _).2
    exact regionByte g.code (by rw [size os];decide)
  have slot := g.returnSlot st
  have stackRead := subinside (Geometry.scratchStack os.profile a.b) slot.1
  have exec : ∀ i < 23, a.executable ((a.calls (indexSite os.profile)).actualEntry + BitVec.ofNat 64 i) := by
    rw [← dest]; exact img.executable
  cases os <;> refine ⟨⟨a.readable,a.writable,a.executable,h.live,code,h.pc.trans dest,layout,ret,can,
    by rw [table];exact g.tableCell.2.2,
    by rw [input];exact g.indexAligned.1,
    by rw [output];exact g.indexAligned.2,stack,h.direction,
    by rw [table];exact subvalid g.state g.tableCell.1,
    by rw [input];exact subvalid g.scratch g.indexCells.1,
    by rw [output];exact subvalid g.scratch g.indexCells.2.1,
    by rw [sp];exact subvalid g.stack stackRead,cv,
    by rw [table];exact fun _ hi => (e.readable _ (.inl (offset_in g.state g.tableCell.1 hi))).1,
    by rw [input];exact fun _ hi => (e.readable _ (.inr (.inr (.inr (offset_in g.stack g.indexInputRead hi))))).1,
    by rw [output];exact fun _ hi => (e.writable _ (g.writeByte g.indexWrite hi)).1,
    by rw [sp];exact fun _ hi => (e.readable _ (.inr (.inr (.inr (offset_in g.stack stackRead hi))))).1,
    exec,by rw [output,table];exact g.indexTable,
    by rw [output,input];exact g.indexApart.2,
    by rw [sp,output];exact fun _ _ => g.returnApart st,
    away,witness⟩⟩

end Quic.StreamOut.X86_64
