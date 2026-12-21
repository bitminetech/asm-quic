import Proofs.QuicStreamTellARM64FrontSites
import Proofs.QuicStreamTellFrontKeep

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

open Arm64
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def headLog (b : Buffers) : List Event :=
  [⟨b.entry+240,4,[(.read,b.stream+304,8)]⟩,
   ⟨b.entry+244,4,[]⟩]

theorem headScope (e : Loaded l a) : Scoped os.profile a.b (headLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+304,8)) (show reads os.profile a.b (a.b.stream+304) 8 from .inl (g.streamRead (d := 304) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def finalPC : Nat := 528
def inspectPC : Nat := 248
def headPC (v : Address) := if v = 0 then finalPC else inspectPC
def HeadReg (t : Arm64.State) (v : Address) := reg t 21 = v

theorem loadHead (e : Loaded l a) {u0 : Arm64.State} {v : Address}
    (act : Active a u0 receivePC)
    (word : Quic.StreamFree.Registered.wordAt (bytes u0.mem) (a.b.stream+304) = v) :
    ∃ t, Path engine os.profile a.b (headLog a.b) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t (headPC v) ∧ HeadReg t v := by
  have g := e.geometry
  have rd := g.streamRead (n := 8) (d := 304) (by decide) (by decide)
  have p0 : u0.pc = a.b.entry+240 := act.pc
  have addr := act.stream
  have val : u0.mem.read64 (reg u0 20+304) = v := by
    have fit : (a.b.stream+304).toNat+8 ≤ 2^64 := subvalid g.state rd
    rw [addr,read_word _ _ fit]
    exact word
  have r0 := at_inst240 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [addr];exact .inl rd))
  let u1 := inst240 u0
  change Path engine os.profile a.b [⟨a.b.entry+240,4,[(.read,reg u0 20+304,8)]⟩] u0 u1 at r0
  rw [addr] at r0
  have p1 : u1.pc = a.b.entry+244 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst244 (s := u1) e act.frame act.live p1
  have eq : reg u1 21 = v := val
  rw [inst244,eq] at r1
  by_cases h : v = 0
  · rw [headPC,if_pos h]
    rw [if_pos h] at r1
    let u2 := {u1 with pc := u1.pc+284}
    change Path engine os.profile a.b [⟨a.b.entry+244,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+528 := by
      change u1.pc+284 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,rfl,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,
      act.connection,act.freed,act.live,act.vectors,act.platform⟩,val⟩
  · rw [headPC,if_neg h]
    rw [if_neg h] at r1
    let u2 := {u1 with pc := u1.pc+4}
    change Path engine os.profile a.b [⟨a.b.entry+244,4,[]⟩] u1 u2 at r1
    have p2 : u2.pc = a.b.entry+248 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    exact ⟨u2,r0.append r1,rfl,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,
      act.connection,act.freed,act.live,act.vectors,act.platform⟩,val⟩

end Quic.StreamTell.ARM64
