import Expected.QuicStreamOutARM64IndexImage
import Proofs.QuicStreamOutIndexAccess
import Proofs.QuicStreamOutARM64IndexLaunch


namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}


open Quic.HeapAlloc.Registered (offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (subvalid subinside)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

theorem LiveIndex.values (e : Loaded l a) (h : LiveIndex a s) :
    s.mem.read64 (tablePtr a.b) = BitVec.ofNat 64 a.b.table ∧
    s.mem.read64 (indexInput os.profile a.b) = BitVec.ofNat 64 a.b.streamOffset := by
  have g := e.geometry
  have tab : (tablePtr a.b).toNat + 8 ≤ 2^64 := subvalid g.state g.tableCell.1
  have arg : (indexInput os.profile a.b).toNat + 8 ≤ 2^64 := subvalid g.scratch g.indexCells.1
  have ofst : indexOffset os.profile = 0 := by cases os <;> rfl
  constructor
  · rw [read_word _ _ tab]
    exact h.bank.table g e.fields (read_word _ _ tab)
  · rw [read_word _ _ arg]
    rw [indexInput,ofst]
    exact h.bank.value 0 _ List.mem_cons_self

theorem indexTarget (e : Loaded l a) :
    a.b.child .index = (a.calls (indexSite os.profile)).actualEntry :=
  Call.lookup.target e.located

theorem grantIndex (e : Loaded l a) (img : IndexImage a) (h : LiveIndex a s) :
    indexGrant os a s := by
  have g := e.geometry
  have st : os.profile.stack = 0 := by cases os <;> rfl
  have width : StreamIndex.Registered.fetchExtent os.profile = 40 := by cases os <;> rfl
  have dest := indexTarget e
  have table : StreamIndex.ARM64.tablePtr s = tablePtr a.b := h.table
  have input : StreamIndex.ARM64.indexPtr s = indexInput os.profile a.b := h.input
  have output : StreamIndex.ARM64.outputPtr s = indexOutput os.profile a.b := h.output
  have arena : s.readReg64 (.gpr 27) = a.b.arena := h.arena
  have sp : s.sp = childSP os.profile a.b := h.sp
  have stack : s.sp.toNat % 16 = 0 := by rw [sp,childSP,g.nested_aligned,st]
  have ret : s.readReg64 (.gpr 30) =
      (a.calls (indexSite os.profile)).actualCall + 4 := by
    have r : resume a.b .lookup = continuation (a.calls (indexSite os.profile)) := resume_eq e _
    rw [continuation,show os.profile.callLength = 4 by cases os <;> rfl] at r
    exact h.returning.trans r
  have layout : ∃ layout : StreamIndex.Layout (StreamIndex.ARM64.input s).table (StreamIndex.ARM64.input s).index,
      layout.stream.stateBase = s.readReg64 (.gpr 27) ∧
      StreamIndex.ARM64.tablePtr s = layout.stream.stateBase + BitVec.ofNat 64 Quic.StreamAt.metadataOffset ∧
      (Region.mk (StreamIndex.ARM64.outputPtr s) 8).Disjoint ⟨layout.stream.stateBase,layout.stream.stateSize⟩ := by
    unfold StreamIndex.ARM64.input
    rw [arena,table,input,output]
    exact g.indexLayout (h.values e).1 (h.values e).2
  have cv : (Region.mk (a.calls (indexSite os.profile)).actualEntry 40).Valid := by
    rw [← dest,← width];exact img.region.valid
  have away : ∀ i j, i < 40 → j < 8 →
      (a.calls (indexSite os.profile)).actualEntry + BitVec.ofNat 64 i ≠
        StreamIndex.ARM64.outputPtr s + BitVec.ofNat 64 j := by
    rw [← dest,output,← width]
    exact fun _ _ => g.indexImageApart img.region
  have text := h.frame.text e
  have witness : StreamIndex.Registered.LinkedCall os.profile (a.calls (indexSite os.profile))
      s.mem.read8 (fun v n => s.mem.canExec v n = true)
      (StreamIndex.ARM64.indexPtr s) (StreamIndex.ARM64.outputPtr s) (s.sp) := by
    rw [input,output,sp,childSP,st]
    simp
    apply g.indexLink e.incoming.1 e.located e.link
    · exact text.linked
    · intro v n hit
      rw [MemoryFrame.executable h.frame];exact e.executable _ _ hit
  have code : StreamIndex.ARM64.HasImage (a.calls (indexSite os.profile)).actualEntry s.mem := by
    rw [← dest]
    exact img.code _ (fun _ hit => MemoryFrame.outside h.frame _ (g.indexImmutable img.region hit))
      (MemoryFrame.perm h.frame)
  cases os <;> refine ⟨h.live,code,h.pc.trans dest,layout,ret,
    by rw [table];exact g.tableCell.2.2,
    by rw [input];exact g.indexAligned.1,
    by rw [output];exact g.indexAligned.2,stack,
    by rw [table];exact subvalid g.state g.tableCell.1,
    by rw [input];exact subvalid g.scratch g.indexCells.1,
    by rw [output];exact subvalid g.scratch g.indexCells.2.1,cv,
    by rw [table];exact h.frame.read e _ _ (.inl g.tableCell.1),
    by rw [input];exact h.frame.read e _ _ (.inr (.inr (.inr g.indexInputRead))),
    by rw [output];exact h.frame.write e _ _ g.indexWrite,
    by rw [output,table];exact g.indexTable,
    by rw [output,input];exact g.indexApart.2,away,witness⟩

end Quic.StreamOut.ARM64
