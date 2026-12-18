import Proofs.QuicFrameCloseARM64DrainAccess

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem timerEntry (e : Loaded load a) (d : DrainLease a) (h : DrainReady a s) :
    Quic.CloseTimer.ARM64.Entry a.b.timer (s.setPC a.b.timer) := by
  have g := e.geometry
  have image := (d.text s.mem (drainFixed e h) (MemoryFrame.perm h.held.frame)).2
  have stack := drainStack h
  have size : os.profile.stack = 0 := by cases os <;> rfl
  have conn := g.stateChild
  have clock := g.clockChild
  have timer := g.codeChild (timerRegion a) (timerSize a)
  have period := g.codeChild (periodRegion a) (periodSize a)
  have aligned := g.child_aligned
  rw [size] at conn clock timer period aligned
  have ptr : Quic.PTOPeriodUncapped.ARM64.ptr (s.setPC a.b.timer) 0 = a.b.state := h.conn
  have now : Quic.PTOPeriodUncapped.ARM64.ptr (s.setPC a.b.timer) 1 = a.b.now := h.time
  have sp : (s.setPC a.b.timer).sp = a.b.childSP os.profile := stack
  have low : Quic.CloseTimer.ARM64.stackBase (s.setPC a.b.timer) = a.b.stackBase os.profile :=
    (congrArg (· - 48) sp).trans (childBase _ _)
  refine ⟨image.1,?_,rfl,h.held.live,?_,?_,returnAligned (s := s) e h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [ptr,now,low,sp,periodAddress e]
  · exact image.2
  · exact aligned
  · exact g.childLow
  · exact g.stateExtent
  · exact g.clockExtent
  · exact g.stateClock
  · exact conn
  · exact clock
  · exact timer
  · exact period
  · exact g.codeState (timerRegion a) (timerSize a)
  · exact g.codeState (periodRegion a) (periodSize a)
  · exact MemoryFrame.readable h.held.frame _ _ d.clock
  · exact readConn e h 2280 (by decide)
  · exact readConn e h 2272 (by decide)
  · exact readConn e h 2096 (by decide)
  · exact readConn e h 2296 (by decide)
  · exact writeConn e h 2296 (by decide)
  · exact writeConn e h 2336 (by decide)
  · exact writeConn e h 2304 (by decide)
  · exact writeConn e h 2344 (by decide)
  · exact fun i => (stackAccess e h i).1
  · exact fun i => (stackAccess e h i).2

end Quic.FrameClose.ARM64
