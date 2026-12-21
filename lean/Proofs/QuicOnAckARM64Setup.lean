import Proofs.QuicOnAckReadWord
import Proofs.QuicOnAckARM64RequestSites
import Proofs.QuicOnAckARM64SaveFrame

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

structure Active (a : Invocation os) (q : Request) (t : Arm64.State) (i : Nat) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + BitVec.ofNat 64 i
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  ranges : reg t 21 = a.b.ranges
  space : reg t 20 = q.space
  count : reg t 22 = q.count
  delay : reg t 23 = q.delay
  connection : reg t 19 = a.b.connection

  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

def setupLog (b : Buffers) : List Event :=
  [⟨b.entry+28,4,[]⟩,
   ⟨b.entry+32,4,[]⟩,
   ⟨b.entry+36,4,[(.read,b.request,16)]⟩,
   ⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[]⟩,
   ⟨b.entry+48,4,[(.read,b.request+16,16)]⟩,
   ⟨b.entry+52,4,[]⟩]

theorem setupScope (e : Loaded l a) : Scoped os.profile a.b (setupLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 28)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,16)) (by simpa using g.requestRead (d := 0) (n := 16) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 40)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,16)) (g.requestRead (d := 16) (n := 16) (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem setup (e : Loaded l a) {q : Request}
    (input : Arguments a.b (bytes a.initial.mem) q) (c : Children Arm64.State) :
    ∃ s t, Route engine os.profile a.b c
      (.step (firstEvent a.b) :: (initLog os.profile a.b).map Observation.step) a.initial s ∧
      Path engine os.profile a.b (setupLog a.b) s t ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (initialSlots a.initial) ∧
      reg t 25 = 0 ∧ Active a q t 56 := by
  obtain ⟨u0,beg,f0,bank,sp,p0,arena,request,ranges,live,vec,platform⟩ := prologue e c
  have g := e.geometry
  have args := bank.arguments g input
  have fit : a.b.request.toNat + 8 ≤ 2^64 := by simpa using g.requestFit (d := 0) (by decide)
  have r0 := at_inst28 (s := u0) e f0 live p0
  let u1 := inst28 u0
  change Path engine os.profile a.b [⟨a.b.entry+28,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+32 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst32 (s := u1) e f0 live p1
  let u2 := inst32 u1
  change Path engine os.profile a.b [⟨a.b.entry+32,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+36 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have loc2 : reg u2 1 = a.b.request := request
  have val0 : u2.mem.read64 (reg u2 1) = BitVec.ofNat 64 a.b.conn := by
    erw [loc2,read_word _ _ fit]
    exact args.conn
  have val8 : u2.mem.read64 (reg u2 1 + 0 + 8) = q.space := by
    erw [loc2,BitVec.add_assoc,show (0 : Address) + 8 = 8 by decide,read_word _ _ (g.requestFit (d := 8) (by decide))]
    exact args.space
  have r2 := at_inst36 (s := u2) e f0 live p2
    (Framed.read e f0 _ _ (by rw [loc2]; simpa [BitVec.add_assoc] using g.requestRead (d := 0) (n := 8) (by decide) (by decide)))
    (Framed.read e f0 _ _ (by rw [loc2]; simpa [BitVec.add_assoc] using g.requestRead (d := 8) (n := 8) (by decide) (by decide)))
  let u3 := inst36 u2
  change Path engine os.profile a.b [⟨a.b.entry+36,4,[(.read,reg u2 1,16)]⟩] u2 u3 at r2
  rw [loc2] at r2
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
  have loc5 : reg u5 1 = a.b.request := request
  have val16 : u5.mem.read64 (reg u5 1 + 16) = q.count := by
    erw [loc5,read_word _ _ (g.requestFit (d := 16) (by decide))]
    exact args.count
  have val24 : u5.mem.read64 (reg u5 1 + 16 + 8) = q.delay := by
    erw [loc5,BitVec.add_assoc,show (16 : Address) + 8 = 24 by decide,read_word _ _ (g.requestFit (d := 24) (by decide))]
    exact args.delay
  have r5 := at_inst48 (s := u5) e f0 live p5
    (Framed.read e f0 _ _ (by rw [loc5]; simpa [BitVec.add_assoc] using g.requestRead (d := 16) (n := 8) (by decide) (by decide)))
    (Framed.read e f0 _ _ (by rw [loc5]; simpa [BitVec.add_assoc] using g.requestRead (d := 24) (n := 8) (by decide) (by decide)))
  let u6 := inst48 u5
  change Path engine os.profile a.b [⟨a.b.entry+48,4,[(.read,reg u5 1+16,16)]⟩] u5 u6 at r5
  rw [loc5] at r5
  have p6 : u6.pc = a.b.entry+52 := by
    change u5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst52 (s := u6) e f0 live p6
  let u7 := inst52 u6
  change Path engine os.profile a.b [⟨a.b.entry+52,4,[]⟩] u6 u7 at r6
  have p7 : u7.pc = a.b.entry+56 := by
    change u6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  have conn : reg u7 19 = a.b.connection := by
    change reg u0 0 + u2.mem.read64 (reg u2 1) = _
    rw [val0,arena];rfl
  have activeSP : u7.sp = a.b.fp os.profile := by
    change u0.sp - 48 = _
    rw [sp];bv_omega
  exact ⟨u0,u7,beg,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),bank,rfl,
    f0,p7,activeSP,arena,ranges,val8,val16,val24,conn,live,vec,platform⟩

end Quic.OnAck.ARM64
