import Proofs.QuicStreamTellPortion
import Proofs.QuicStreamTellARM64PortionSites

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

def limitLog (b : Buffers) (x : Segment) : List Event :=
  [⟨b.entry+296,4,[]⟩,
   ⟨b.entry+300,4,[]⟩,
   ⟨b.entry+304,4,[(.read,blockPtr b x+16,8)]⟩]

theorem limitScope (e : Loaded l a) {x : Segment} (span : BlockSpan a.b x) : Scoped os.profile a.b (limitLog a.b x) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,blockPtr a.b x+16,8)) (show reads os.profile a.b (blockPtr a.b x+16) 8 from .inl (span.field g (d := 16) (by decide))))) ?_
  exact .empty

def selectPC : Nat := 308

theorem readLimit (e : Loaded l a) {u0 : Arm64.State} {room : Nat} {x : Segment}
    (act : Active a u0 (roomFitsPC .data))
    (enough : 40 ≤ room) (available : reg u0 0 = BitVec.ofNat 64 room)
    (head : HeadReg u0 (BitVec.ofNat 64 x.block)) (ptr : BlockReg u0 (blockPtr a.b x))
    (span : BlockSpan a.b x)
    (len : Quic.StreamFree.Registered.wordAt (bytes u0.mem) (blockPtr a.b x+16) = BitVec.ofNat 64 x.data.length) :
    ∃ t, Path engine os.profile a.b (limitLog a.b x) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t selectPC ∧
      HeadReg t (BitVec.ofNat 64 x.block) ∧ BlockReg t (blockPtr a.b x) ∧
      reg t 23 = BitVec.ofNat 64 (budget room) ∧ reg t 24 = BitVec.ofNat 64 x.data.length := by
  have g := e.geometry
  have rd := span.field g (d := 16) (by decide)
  have p0 : u0.pc = a.b.entry+296 := act.pc
  have fit : (blockPtr a.b x+16).toNat+8 ≤ 2^64 := subvalid g.state rd
  have r0 := at_inst296 (s := u0) e act.frame act.live p0
  let u1 := inst296 u0
  change Path engine os.profile a.b [⟨a.b.entry+296,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+300 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst300 (s := u1) e act.frame act.live p1
  let u2 := inst300 u1
  change Path engine os.profile a.b [⟨a.b.entry+300,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+304 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have base : reg u2 22 = blockPtr a.b x := ptr
  have length : u2.mem.read64 (reg u2 22+16) = BitVec.ofNat 64 x.data.length := by
    rw [base,read_word _ _ fit];exact len
  have r2 := at_inst304 (s := u2) e act.frame act.live p2 (act.frame.read e _ _ (by rw [base];exact .inl rd))
  let u3 := inst304 u2
  change Path engine os.profile a.b [⟨a.b.entry+304,4,[(.read,reg u2 22+16,8)]⟩] u2 u3 at r2
  rw [base] at r2
  have p3 : u3.pc = a.b.entry+308 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have high : reg u3 23 = BitVec.ofNat 64 (budget room) := by
    change (reg u0 0 &&& (-8))-32 = _
    rw [available,budgetWord enough]
  exact ⟨u3,r0.append (r1.append r2),rfl,⟨act.frame,p3,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.freed,act.live,act.vectors,act.platform⟩,head,ptr,high,length⟩

end Quic.StreamTell.ARM64
