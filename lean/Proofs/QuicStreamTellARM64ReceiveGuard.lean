import Proofs.QuicStreamTellARM64OpenCost
import Proofs.QuicStreamTellOpenBytes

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

def guardLog (b : Buffers) : List Event :=
  [⟨b.entry+228,4,[(.read,b.stream+48,8)]⟩,
   ⟨b.entry+232,4,[]⟩,
   ⟨b.entry+236,4,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped os.profile a.b (guardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 228)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads os.profile a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardPath (e : Loaded l a) {u0 : Arm64.State} {fl : Address}
    (active : Active a u0 228)
    (word : Quic.StreamFree.Registered.wordAt (bytes u0.mem) (a.b.stream+48) = fl)
    (pending : fl &&& 2 = 0) :
    ∃ t, Path engine os.profile a.b (guardLog a.b) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t 240 := by
  obtain ⟨f0,p0,sp,arena,actions,stream,conn,freed,live,vec,plat⟩ := active
  have g := e.geometry
  have addr0 : reg u0 20 = a.b.stream := stream
  have rd0 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val0 : u0.mem.read64 (reg u0 20+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd0
    rw [addr0,read_word _ _ fit]
    exact word
  have r0 := at_inst228 (s := u0) e f0 live p0
    (f0.read e _ _ (by rw [addr0];exact .inl rd0))
  let u1 := inst228 u0
  change Path engine os.profile a.b [⟨a.b.entry+228,4,[(.read,reg u0 20+48,8)]⟩] u0 u1 at r0
  rw [addr0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.pc = a.b.entry+232 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst232 (s := u1) e f1 live p1
  let u2 := inst232 u1
  change Path engine os.profile a.b [⟨a.b.entry+232,4,[]⟩] u1 u2 at r1
  have f2 : Framed a u2 := f1
  have p2 : u2.pc = a.b.entry+236 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst236 (s := u2) e f2 live p2
  have test2 : ConditionHolds .EQ u2.pstate = true := by
    have same : reg u1 9 = fl := val0
    change (reg u1 9 &&& 2 == 0) = true
    rw [same]
    exact beq_iff_eq.mpr pending
  have ne : ConditionHolds .NE u2.pstate = false := by
    change (! ConditionHolds .EQ u2.pstate) = false
    rw [test2];rfl
  rw [inst236,ne,if_neg (by decide)] at r2
  let u3 := {u2 with pc := u2.pc+4}
  change Path engine os.profile a.b [⟨a.b.entry+236,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+240 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have gate : Path engine os.profile a.b (guardLog a.b) u0 u3 :=
    r0.append (r1.append r2)
  exact ⟨u3,gate,rfl,f2,p3,sp,arena,actions,stream,conn,
    freed,live,vec,plat⟩

end Quic.StreamTell.ARM64
