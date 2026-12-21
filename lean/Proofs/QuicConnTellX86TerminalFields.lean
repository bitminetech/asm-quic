import Proofs.QuicConnTellValues
import Proofs.QuicConnTellX86Flags

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}

open Quic.StreamFree.Registered (wordAt written)
variable {record : Address} {m : Bytes} {slots : List (Nat × Address)} {q : Request} {c : Cursor}

def joinFailureLog (b : Buffers) : List Event :=
  [⟨b.entry+542,2,[]⟩]

theorem joinFailureScope (e : Loaded l a) : Scoped os.profile a.b (joinFailureLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 542)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem joinFailure (e : Loaded l a) (act : Active a s 542)
    (ptr : s.regs.rbp = record) :
    ∃ t, Path engine os.profile a.b (joinFailureLog a.b) s t ∧
      Active a t 648 ∧ t.regs.rbp = record ∧ bytes t.mem = bytes s.mem := by
  have pc : s.rip = a.b.entry+542 := act.pc
  have path := at_inst542 e act.frame act.live pc
  have canon : canonical (a.b.entry+648) = true :=
    (e.executable _ (e.geometry.site (d := 648) (by rw [size os];decide))).2
  have tgt : s.rip+2+104 = a.b.entry+648 := by rw [pc];simp only [BitVec.add_assoc];rfl
  unfold inst542 at path
  erw [tgt,Cpu.setRipChecked,if_pos canon] at path
  let t := {s with rip := a.b.entry+648}
  change Path engine os.profile a.b [⟨s.rip,2,[]⟩] s t at path
  rw [pc] at path
  exact ⟨t,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
    act.live,act.direction,act.ambient⟩,ptr,rfl⟩

def tagLog (b : Buffers) (record : Address) (known : Bool) :=
  if known then closingTagLog b record else failureTagLog b record ++ joinFailureLog b

theorem terminalTag (known : Bool) (e : Loaded l a) (act : Active a s (if known then 640 else 534))
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+24) = q.tag) :
    ∃ t, Path engine os.profile a.b (tagLog a.b record known) s t ∧
      Active a t 648 ∧ t.regs.rbp = record ∧
      Installed os.profile a.b (written m (record+24) q.tag) (bytes t.mem) slots := by
  cases known
  · obtain ⟨u,path,next,pos,done⟩ := putFailureTag e act ptr room bank input
    obtain ⟨t,step,last,out,mem⟩ := joinFailure e next pos
    exact ⟨t,path.append step,last,out,by rw [mem];exact done⟩
  · exact putClosingTag e act ptr room bank input

def terminalLog (b : Buffers) (record : Address) (known : Bool) :=
  tagLog b record known ++ (reasonLog b record ++ (errorLog b record ++ goneLog b))

theorem terminalScope (e : Loaded l a) (room : RecordRoom a.b record 48) (known : Bool) :
    Scoped os.profile a.b (terminalLog a.b record known) := by
  refine Scoped.append ?_ ((reasonScope e room).append ((errorScope e room).append (goneScope e)))
  cases known
  · exact (failureTagScope e room).append (joinFailureScope e)
  · exact closingTagScope e room

theorem terminalFields (known : Bool) (e : Loaded l a) (act : Active a s (if known then 640 else 534))
    (ptr : s.regs.rbp = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (data : Details a.b m q c) :
    ∃ t, Path engine os.profile a.b (terminalLog a.b record known) s t ∧
      Active a t 669 ∧ Installed os.profile a.b (closingFields a.b m record q c) (bytes t.mem) slots := by
  have g := e.geometry
  obtain ⟨u,r0,a0,p0,b0⟩ := terminalTag known e act ptr room bank (data.installed g bank).tag
  have d0 := data.store g (room.field g (i := 24) (by decide)) q.tag
  obtain ⟨v,r1,a1,p1,b1⟩ := putReason e a0 p0 room b0 (d0.installed g b0).reason
  have d1 := d0.store g (room.field g (i := 32) (by decide)) q.reason
  obtain ⟨w,r2,a2,_,b2⟩ := putError e a1 p1 room b1 (d1.installed g b1).error
  have d2 := d1.store g (room.field g (i := 40) (by decide)) q.error
  obtain ⟨t,r3,last,out⟩ := goneStep e a2 b2 (d2.installed g b2).flags
  exact ⟨t,r0.append (r1.append (r2.append r3)),last,out⟩

end Quic.ConnTell.X86_64
