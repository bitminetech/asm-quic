import Proofs.QuicAppFramesEcho
import Proofs.QuicAppFramesRecordArea
import Expected.QuicAppFramesVarint
import Proofs.QuicAppFramesX86EchoSites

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


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {n : Nat} {m : Bytes}

open Quic.StreamFree.Registered (wordAt)

def echoLog (b : Buffers) (n : Nat) : List Event :=
  [⟨b.entry+250,5,[(.write,b.atByte n,1)]⟩,
   ⟨b.entry+255,7,[(.read,b.connection+2376,8)]⟩,
   ⟨b.entry+262,5,[(.write,b.atByte (n+1),8)]⟩,
   ⟨b.entry+267,4,[]⟩]

theorem echo (e : Loaded l a) (h : Active a s 250 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (controlSlots a))
    {w : Address} (challenge : wordAt m (a.b.connection+2376) = w)
    (fit : n+9 ≤ a.b.q.room) :
    ∃ t m', Path engine os.profile a.b (echoLog a.b n) s t ∧
      Active a t 271 (n+9) ∧ Placed m m' (a.b.atByte n) (27 :: echoBytes w) ∧
      Installed os.profile a.b m' (bytes t.mem) (controlSlots a) ∧
      Scoped os.profile a.b (echoLog a.b n) := by
  have g := e.geometry
  have room : n < a.b.q.room := by omega
  have hit : Writable os.profile a.b (a.b.atByte n) := .inr (.inr (.inl (g.atByteHit room)))
  have rd : reads os.profile a.b (a.b.connection+2376) 8 := .inl g.echoRead
  have wr := g.echoWrite (n := n+1) fit
  have p0 : s.rip = a.b.entry+250 := h.pc
  have f0 := h.frame
  let u1 := inst250 s
  have r0 := at_inst250 (s := s) e f0 h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.write,s.regs.r12,1)]⟩] s u1 at r0
  rw [p0,h.cursor] at r0
  have p1 : u1.rip = a.b.entry+255 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : u1.mem = s.mem.write (a.b.atByte n) 27 := by rw [← h.cursor];rfl
  have f1 : Framed a u1 := h.frame.extend (by rw [store];exact byteFrame _ hit _)
  have wrote : ByteWrite (bytes s.mem) (bytes u1.mem) (a.b.atByte n) 27 := by
    rw [store];exact byteWrite _ _ _
  have value : u1.mem.readSize .q (s.regs.rbx+2376) = w := by
    rw [h.connection,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.state g.echoRead)]
    refine (sameWord g.state g.echoRead ?_).trans ((bank.connectionWord g (d := 2376) (by decide)).trans challenge)
    intro v hv
    exact g.outsideWire (n := n) (xs := [27]) room wrote.single v
      ((List.pairwise_cons.mp g.apart).1 a.b.wire (by simp) v hv)
  let u2 := inst255 u1
  have r1 := at_inst255 (s := u1) e f1 h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,7,[(.read,(s.regs.rbx+2376),8)]⟩] u1 u2 at r1
  rw [p1,h.connection] at r1
  have p2 : u2.rip = a.b.entry+262 := by
    change u1.rip+7 = _
    rw [p1,BitVec.add_assoc];rfl
  have f2 : Framed a u2 := f1
  let u3 := inst262 u2
  have r2 := at_inst262 (s := u2) e f2 h.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,5,[(.write,(s.regs.r12+1),8)]⟩] u2 u3 at r2
  rw [p2,h.cursor,atByte_next] at r2
  have p3 : u3.rip = a.b.entry+267 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  obtain ⟨f3,mem⟩ := store_at e f2 (t := u3) (w := w) wr
    (by rw [← atByte_next,← h.cursor,← value];rfl)
  have put := echoStore (g.atByteBound (n := n+1) (i := 8) fit) mem
  let u4 := inst267 u3
  have r3 := at_inst267 (s := u3) e f3 h.live p3
  change Path engine os.profile a.b [⟨u3.rip,4,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+271 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have f4 : Framed a u4 := f3
  have len : n + ([(27 : UInt8)].length + (echoBytes w).length) ≤ a.b.q.room := by simpa using fit
  have all : Placed (bytes s.mem) (bytes u4.mem) (a.b.atByte n) (27 :: echoBytes w) :=
    placedAppend g wrote.single put len
  obtain ⟨m',placed,kept⟩ := bank.placed g (by simpa using fit) all
  refine ⟨u4,m',r0.append (r1.append (r2.append r3)),
    ⟨f4,p4,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.live,h.direction,h.ambient⟩,placed,kept,?_⟩
  · change s.regs.r12+9 = _
    rw [h.cursor]
    exact atByte_add a.b n 9
  refine Scoped.cons (g.observed (d := 250)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.atByte n,1)) (g.atByteWrite room))) ?_
  refine Scoped.cons (g.observed (d := 255)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.read,a.b.connection+2376,8)) (rd))) ?_
  refine Scoped.cons (g.observed (d := 262)
    (by rw [size os];decide) (by decide) (singleAccess (x := (.write,a.b.atByte (n+1),8)) (wr))) ?_
  refine Scoped.cons (g.observed (d := 267)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.AppFrames.X86_64
