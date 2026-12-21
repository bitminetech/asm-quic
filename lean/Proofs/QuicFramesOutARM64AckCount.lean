import Proofs.QuicFramesOutARM64AckFlags
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

theorem Opened.ackData {i : Nat} (e : Loaded l a) (h : Opened a s i) :
    AckFields a.b (s.mem.read64) :=
  h.2.ackFields e.geometry e.fields (fun v fit => Quic.TPWrite.ARM64.read_word _ _ fit) (fun v fit => Quic.TPWrite.ARM64.read_word _ _ fit)

def loadCountLog (b : Buffers) : List Event :=
  [⟨b.entry+96,4,[(.read,b.sprec+40,8)]⟩]

theorem loadCountScope (e : Loaded l a) : Scoped os.profile a.b (loadCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 96)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec+40,8)) (show reads os.profile a.b (a.b.sprec+40) 8 from .inl (g.spaceRead (i := 40) (by decide))))) ?_
  exact .empty

theorem loadCount (e : Loaded l a) (h : Opened a s 96) :
    ∃ t, Path engine os.profile a.b (loadCountLog a.b) s t ∧
      Opened a t 100 ∧ CountReg t a.b.ackCount.toBitVec := by
  have g := e.geometry
  have value := (h.ackData e).count
  have act := h.1
  let t := inst96 s
  have r := at_inst96 e act.frame act.live act.pc (act.frame.read e _ _ (by rw [act.sprec];exact .inl (g.spaceRead (i := 40) (by decide))))
  change Path engine os.profile a.b [⟨a.b.entry+96,4,[(.read,reg s 26+40,8)]⟩] s t at r
  rw [act.sprec] at r
  have pc : t.pc = a.b.entry+100 := by
    change s.pc+4 = _
    rw [act.pc,BitVec.add_assoc];rfl
  refine ⟨t,r,⟨⟨act.frame,pc,act.sp,act.arena,act.packet,act.connection,act.cursor,act.limit,act.start,act.report,act.sprec,act.space,act.live,act.vectors,act.platform⟩,h.2⟩,?_⟩
  change s.mem.read64 (reg s 26+40) = _
  rw [act.sprec];exact value

def countTestLog (b : Buffers) : List Event :=
  [⟨b.entry+112,4,[]⟩]

theorem countTestScope (e : Loaded l a) : Scoped os.profile a.b (countTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 112)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem countTest (e : Loaded l a) (h : Active a s 112 n)
    (value : CountReg s a.b.ackCount.toBitVec) :
    ∃ t, Path engine os.profile a.b (countTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.ackCount = 0 then 564 else 116) n := by
  have eq : a.b.ackCount.toBitVec = 0 ↔ a.b.ackCount = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  unfold CountReg at value
  have path := at_inst112 e h.frame h.live h.pc
  rw [inst112,value] at path
  by_cases z : a.b.ackCount = 0
  · rw [if_pos (eq.mpr z)] at path
    rw [if_pos z]
    exact ⟨_,path,rfl,⟨h.frame,by change s.pc+452 = _;rw [h.pc,BitVec.add_assoc];rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · rw [if_neg (mt eq.mp z)] at path
    rw [if_neg z]
    exact ⟨_,path,rfl,⟨h.frame,by change s.pc+4 = _;rw [h.pc,BitVec.add_assoc];rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
