import Proofs.QuicFrameCloseX86DrainAccess

namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

open Quic.PTOPeriodUncapped.X86_64 (address)

theorem timerEntry (e : Loaded load a) (d : DrainLease a) (h : DrainReady a s) :
    Quic.CloseTimer.X86_64.Entry a.b.timer {s with rip := a.b.timer} a.readable a.writable a.executable := by
  have g := e.geometry
  have image := (d.text s.mem (drainFixed e h)).2
  have stack := drainStack h
  have size : os.profile.stack = 8 := by cases os <;> rfl
  have conn := g.stateChild
  have clock := g.clockChild
  have timer := g.codeChild (timerRegion a) (timerSize a)
  have period := g.codeChild (periodRegion a) (periodSize a)
  have aligned := g.child_aligned
  have childHi : (a.b.childSP os.profile).toNat + 8 ≤ 2^64 := by
    have f := (nested_cell e).1.fit
    rw [← stack,h.sp]
    exact f
  rw [size] at conn clock timer period aligned
  have low : s.regs.rsp - 48 = a.b.stackBase os.profile :=
    (congrArg (· - 48) stack).trans (childBase _ _)
  refine ⟨image.1,?_,h.held.live,rfl,?_,?_,?_,(congrArg Prod.fst h.held.ambient).trans e.direction,
    ?_,?_,?_,?_,?_,returnCanonical (s := s) e h,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp only [Quic.CloseTimer.X86_64.stackBase,h.conn,h.time,low,periodAddress e]
  · exact image.2
  · rw [stack];exact g.childLow
  · rw [stack];exact childHi
  · rw [stack];exact aligned
  · exact g.stateExtent
  · exact g.clockExtent
  · exact fun i hi => (stackAccess e i hi).2
  · exact fun i hi => (stackAccess e i hi).1
  · exact writeStack e
  · exact (clockAccess e).1
  · exact (clockAccess e).2
  · intro off hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (connAccess e 2272 (by decide)).1
    · exact (connAccess e 2280 (by decide)).1
    · exact (connAccess e 2096 (by decide)).1
    · exact (connAccess e 2296 (by decide)).1
  · intro off hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact (connAccess e 2296 (by decide)).2
    · exact (connAccess e 2336 (by decide)).2
    · exact (connAccess e 2304 (by decide)).2
    · exact (connAccess e 2344 (by decide)).2
  · exact periodExtent e
  · exact fun i hi => (codeAccess e (periodRegion a) (periodSize a) i hi).1
  · exact fun i hi => (codeAccess e (periodRegion a) (periodSize a) i hi).2
  · exact timerExtent e
  · exact fun i hi => (codeAccess e (timerRegion a) (timerSize a) i hi).1
  · exact fun i hi => (codeAccess e (timerRegion a) (timerSize a) i hi).2
  · exact g.stateClock
  · exact conn
  · exact clock
  · exact g.codeState (timerRegion a) (timerSize a)
  · exact timer
  · exact g.codeState (periodRegion a) (periodSize a)
  · exact period

end Quic.FrameClose.X86_64
