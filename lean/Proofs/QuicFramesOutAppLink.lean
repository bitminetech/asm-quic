import Proofs.QuicFramesOutAckLink
import Expected.QuicAppFramesRegions
import Expected.QuicFramesOutRegions
import Proofs.QuicFramesOutAppGeometry

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}


open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered (Edge readsImage)

set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

def appEdge (p : Profile) :=
  (AppFrames.Registered.linkMap p).incoming[0]'(by cases p <;> decide)

theorem appWindow (p : Profile) : Window p .application (appEdge p) := by
  unfold Window
  cases p <;> decide +kernel

theorem appLinked {l : Load p} {calls : Calls p}
    (g : Geometry p b) (base : l.linkedEntry = (linkMap p).entry)
    (placed : Located l calls b) (bound : Resolved l calls)
    {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (text : readsImage read b.entry (fetchImage p))
    (permission : ∀ v n, inside (b.code p) v n → exec v n)
    (room : b.start+q.app.wire.length ≤ 1184) :
    AppFrames.Registered.callerBinding (calls (Call.application.index p))
      (appBuf p b q r targets) read exec := by
  have dest : (callSite (Call.application.index p)).entry = (AppFrames.Registered.linkMap p).entry :=
    by cases p <;> rfl
  have site : (callSite (Call.application.index p)).edge.site = (appEdge p).site :=
    by cases p <;> rfl
  obtain ⟨entry,call,_⟩ := bound (Call.application.index p)
  obtain ⟨len,span,bytes⟩ := (appWindow p).loaded g base placed bound text
  have edge : appEdge p ∈ (AppFrames.Registered.linkMap p).incoming :=
    List.getElem_mem _
  have code : b.state.Disjoint (b.code p) := g.separateReads _ (by simp [Buffers.exclusive]) _
    (List.mem_cons_self)
  exact ⟨entry.trans dest,appEdge p,edge,call.trans site,len,subvalid g.code span,
    fun v h k => code v h (submem span k),
    fun _ h k => (g.codeProtected (submem span k)).2.1 h,
    fun _ h k => (g.codeProtected (submem span k)).2.2.2.2
      (submem (g.appStack (r := r) (targets := targets) (q := q)) h),
    fun _ h k => (g.codeProtected (submem span k)).2.2.1
      (submem (g.appWire (r := r) (targets := targets) room) h),
    fun _ h k => (g.codeProtected (submem span k)).2.2.2.2 (submem g.appOut h),
    permission _ _ span,bytes⟩

end Quic.FramesOut.Registered
