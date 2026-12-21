import Proofs.QuicConnTellReadWord
import Proofs.QuicConnTellARM64GateSites
import Proofs.QuicConnTellARM64Prologue

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

structure Active (a : Invocation os) (t : Arm64.State) (i : Nat) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + BitVec.ofNat 64 i
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  actions : reg t 28 = a.b.actions
  reserve : reg t 21 = a.b.reserve
  connection : reg t 19 = a.b.connection

  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

def setupLog (b : Buffers) : List Event :=
  [⟨b.entry+28,4,[]⟩,
   ⟨b.entry+32,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+36,4,[]⟩,
   ⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped os.profile a.b (setupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 28)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (g.argRead))) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem setup (e : Loaded l a)
    (input : HeapAlloc.readLE (bytes a.initial.mem) a.b.request.toNat 8 = a.b.layout.conn) (c : Children Arm64.State) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (setupLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
      Active a t 48 := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,reserve,actions,live,vec,platform⟩ := prologue e c
  have g := e.geometry
  have fit : a.b.request.toNat+8 ≤ 2^64 := g.args
  have r0 := at_inst28 (s := u0) e f0 live p0
  let u1 := inst28 u0
  change Path engine os.profile a.b [⟨a.b.entry+28,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+32 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have loc : reg u1 1 = a.b.request := request
  have value : u1.mem.read64 (reg u1 1) = BitVec.ofNat 64 a.b.layout.conn := by
    rw [loc,read_word _ _ fit]
    exact bank.conn g input
  have r1 := at_inst32 (s := u1) e f0 live p1 (f0.read e _ _ (by rw [loc];exact g.argRead))
  let u2 := inst32 u1
  change Path engine os.profile a.b [⟨a.b.entry+32,4,[(.read,reg u1 1,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  have p2 : u2.pc = a.b.entry+36 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst36 (s := u2) e f0 live p2
  let u3 := inst36 u2
  change Path engine os.profile a.b [⟨a.b.entry+36,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+40 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst40 (s := u3) e f0 live p3
  let u4 := inst40 u3
  change Path engine os.profile a.b [⟨a.b.entry+40,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+44 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst44 (s := u4) e f0 live p4
  let u5 := inst44 u4
  change Path engine os.profile a.b [⟨a.b.entry+44,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+48 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have conn : reg u5 19 = a.b.connection := by
    change reg u0 0 + u1.mem.read64 (reg u1 1) = _
    rw [value,arena];rfl
  exact ⟨u0,u5,beg,r0.append (r1.append (r2.append (r3.append r4))),bank,
    f0,p5,sp,arena,actions,reserve,conn,live,vec,platform⟩

end Quic.ConnTell.ARM64
