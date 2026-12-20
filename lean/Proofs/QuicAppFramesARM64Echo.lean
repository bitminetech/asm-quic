import Proofs.QuicAppFramesEcho
import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesVarint
import Proofs.QuicAppFramesARM64EchoSites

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


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {n : Nat} {m : Bytes}

open Quic.StreamFree.Registered (wordAt)

def echoLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+252,4,[]⟩,
   ⟨b.entry+256,4,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+260,4,[(.read,b.connection+2376,8)]⟩,
   ⟨b.entry+264,4,[(.write,b.atByte (n+1),8)]⟩]

theorem echo (e : Loaded l a) (h : Active a s 252 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    {w : Address} (challenge : wordAt m (a.b.connection+2376) = w)
    (fit : n+9 ≤ a.b.q.room) :
    ∃ t m', Path engine os.profile a.b (echoLog a.b n) s t ∧
      Active a t 268 (n+9) ∧ Placed m m' (a.b.atByte n) (27 :: echoBytes w) ∧
      Installed os.profile a.b m' (bytes t.mem) (controlSlots a) ∧
      Scoped os.profile a.b (echoLog a.b n) := by
  have g := e.geometry
  have room : n < a.b.q.room := by omega
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit room)))
  have rd : reads os.profile a.b (a.b.connection+2376) 8 := .inl g.echoRead
  have wr := g.echoWrite (n := n+1) fit
  have p0 : s.pc = a.b.entry+252 := h.pc
  have f0 := h.frame
  let u1 := inst252 s
  have r0 := at_inst252 (s := s) e f0 h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+252,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+256 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have f1 : Framed a u1 := f0
  let u2 := inst256 u1
  have r1 := at_inst256 (s := u1) e f1 h.live p1
    (f1.write e _ _ (by change writes os.profile a.b (reg s 21) 1;rw [h.cursor];exact g.atByteWrite room))
  change Path engine os.profile a.b [⟨a.b.entry+256,4,[(.write,reg s 21,1)]⟩] u1 u2 at r1
  rw [h.cursor] at r1
  have p2 : u2.pc = a.b.entry+260 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : u2.mem = s.mem.write8 (a.b.atByte n) 27 := by rw [← h.cursor];rfl
  have f2 : Framed a u2 := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u2.mem) (a.b.atByte n) 27 := by
    rw [store];exact byteWrite _ _ _
  have value : u2.mem.read64 (reg s 19+2376) = w := by
    rw [h.connection,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.state g.echoRead)]
    refine (sameWord g.state g.echoRead ?_).trans ((bank.connectionWord g (d := 2376) (by decide)).trans challenge)
    intro v hv
    exact g.outsideWire (n := n) (xs := [27]) room wrote.single v
      ((List.pairwise_cons.mp g.apart).1 a.b.wire (by simp) v hv)
  let u3 := inst260 u2
  have r2 := at_inst260 (s := u2) e f2 h.live p2
    (f2.read e _ _ (by change reads os.profile a.b ((reg s 19+2376)) 8;rw [h.connection];exact rd))
  change Path engine os.profile a.b [⟨a.b.entry+260,4,[(.read,(reg s 19+2376),8)]⟩] u2 u3 at r2
  rw [h.connection] at r2
  have p3 : u3.pc = a.b.entry+264 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have f3 : Framed a u3 := f2
  let u4 := inst264 u3
  have r3 := at_inst264 (s := u3) e f3 h.live p3
    (f3.write e _ _ (by change writes os.profile a.b ((reg s 21+1)) 8;rw [h.cursor,atByte_next];exact wr))
  change Path engine os.profile a.b [⟨a.b.entry+264,4,[(.write,(reg s 21+1),8)]⟩] u3 u4 at r3
  rw [h.cursor,atByte_next] at r3
  have p4 : u4.pc = a.b.entry+268 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  obtain ⟨f4,mem⟩ := store_at e f3 (t := u4) (w := w) wr
    (by rw [← atByte_next,← h.cursor,← value];rfl)
  have put := echoStore (g.atByteBound (n := n+1) (i := 8) fit) mem
  have len : n + ([(27 : UInt8)].length + (echoBytes w).length) ≤ a.b.q.room := by simpa using fit
  have all : Placed (bytes s.mem) (bytes u4.mem) (a.b.atByte n) (27 :: echoBytes w) :=
    placedAppend g wrote.single put len
  obtain ⟨m',placed,kept⟩ := bank.placed g (by simpa using fit) all
  refine ⟨u4,m',r0.append (r1.append (r2.append r3)),
    ⟨f4,p4,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,placed,kept,?_⟩
  · change reg s 21+1+8 = _
    rw [h.cursor,BitVec.add_assoc]
    exact atByte_add a.b n 9
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.atByte n,1)) (g.atByteWrite room))) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.connection+2376,8)) (rd))) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.atByte (n+1),8)) (wr))) ?_
  exact .empty

end Quic.AppFrames.ARM64
