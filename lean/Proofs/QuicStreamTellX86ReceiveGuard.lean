import Proofs.QuicStreamTellX86OpenCost
import Proofs.QuicStreamTellOpenBytes

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

def guardLog (b : Buffers) : List Event :=
  [⟨b.entry+210,4,[(.read,b.stream+48,1)]⟩,
   ⟨b.entry+214,6,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped os.profile a.b (guardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 210)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+48,1)) (show reads os.profile a.b (a.b.stream+48) 1 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 214)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardPath (e : Loaded l a) {u0 : Cpu} {fl : Address}
    (active : Active a u0 210)
    (word : Quic.StreamFree.Registered.wordAt (bytes u0.mem) (a.b.stream+48) = fl)
    (pending : fl &&& 2 = 0) :
    ∃ t, Path engine os.profile a.b (guardLog a.b) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t 220 := by
  obtain ⟨f0,p0,sp,arena,actions,stream,conn,live,df,amb⟩ := active
  have g := e.geometry
  have addr0 : u0.regs.rbp = a.b.stream := stream
  have rd0 := g.streamRead (n := 8) (d := 48) (by decide) (by decide)
  have val0 : u0.mem.readSize .q (u0.regs.rbp+48) = fl := by
    have fit : (a.b.stream+48).toNat+8 ≤ 2^64 := subvalid g.state rd0
    rw [addr0,read_word _ _ fit]
    exact word
  have r0 := at_inst210 (s := u0) e f0 live p0
  let u1 := inst210 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rbp+48,1)]⟩] u0 u1 at r0
  rw [p0,addr0] at r0
  have f1 : Framed a u1 := f0
  have p1 : u1.rip = a.b.entry+214 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst214 (s := u1) e f1 live p1
  have test1 : Cc.e.eval u1.flags = true := by
    have hbit := byteTest u0.mem (u0.regs.rbp+48) u0.undefBit.1 u0.flags 1 (by decide)
    rw [val0] at hbit
    change Cc.e.eval _ = (fl &&& 2 == 0) at hbit
    exact hbit.trans (beq_iff_eq.mpr pending)
  have ne : Cc.ne.eval u1.flags = false := by
    change (! Cc.e.eval u1.flags) = false
    rw [test1];rfl
  rw [inst214,ne,if_neg (by decide)] at r1
  let u2 := {u1 with rip := u1.rip+6}
  change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+220 := by
    change u1.rip+6 = _
    rw [p1,BitVec.add_assoc];rfl
  have gate : Path engine os.profile a.b (guardLog a.b) u0 u2 :=
    r0.append r1
  exact ⟨u2,gate,rfl,f1,p2,sp,arena,actions,stream,conn,
    live,df,amb⟩

end Quic.StreamTell.X86_64
