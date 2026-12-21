import Proofs.QuicConnTellValues
import Proofs.QuicConnTellARM64Flags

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

open Arm64
variable {s : Arm64.State}

open Quic.StreamFree.Registered (wordAt written)
variable {record : Address} {m : Bytes} {slots : List (Nat × Address)} {q : Request} {c : Cursor}

def joinFailureLog (b : Buffers) : List Event :=
  [⟨b.entry+504,4,[]⟩]

theorem joinFailureScope (e : Loaded l a) : Scoped os.profile a.b (joinFailureLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem joinFailure (e : Loaded l a) (act : Active a s 504)
    (ptr : reg s 20 = record) :
    ∃ t, Path engine os.profile a.b (joinFailureLog a.b) s t ∧
      Active a t 608 ∧ reg t 20 = record ∧ bytes t.mem = bytes s.mem := by
  have pc : s.pc = a.b.entry+504 := act.pc
  have path := at_inst504 e act.frame act.live pc
  let t := inst504 s
  have endPC : t.pc = a.b.entry+608 := by
    change s.pc+104 = _
    rw [pc,BitVec.add_assoc];rfl
  exact ⟨t,path,⟨act.frame,endPC,act.sp,act.arena,act.actions,act.reserve,act.connection,
    act.live,act.vectors,act.platform⟩,ptr,rfl⟩

def tagLog (b : Buffers) (record : Address) (known : Bool) :=
  if known then closingTagLog b record else failureTagLog b record ++ joinFailureLog b

theorem terminalTag (known : Bool) (e : Loaded l a) (act : Active a s (if known then 600 else 496))
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (input : wordAt (bytes s.mem) (a.b.connection+24) = q.tag) :
    ∃ t, Path engine os.profile a.b (tagLog a.b record known) s t ∧
      Active a t 608 ∧ reg t 20 = record ∧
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

theorem terminalFields (known : Bool) (e : Loaded l a) (act : Active a s (if known then 600 else 496))
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 48)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (data : Details a.b m q c) :
    ∃ t, Path engine os.profile a.b (terminalLog a.b record known) s t ∧
      Active a t 636 ∧ Installed os.profile a.b (closingFields a.b m record q c) (bytes t.mem) slots := by
  have g := e.geometry
  obtain ⟨u,r0,a0,p0,b0⟩ := terminalTag known e act ptr room bank (data.installed g bank).tag
  have d0 := data.store g (room.field g (i := 24) (by decide)) q.tag
  obtain ⟨v,r1,a1,p1,b1⟩ := putReason e a0 p0 room b0 (d0.installed g b0).reason
  have d1 := d0.store g (room.field g (i := 32) (by decide)) q.reason
  obtain ⟨w,r2,a2,_,b2⟩ := putError e a1 p1 room b1 (d1.installed g b1).error
  have d2 := d1.store g (room.field g (i := 40) (by decide)) q.error
  obtain ⟨t,r3,last,out⟩ := goneStep e a2 b2 (d2.installed g b2).flags
  exact ⟨t,r0.append (r1.append (r2.append r3)),last,out⟩

end Quic.ConnTell.ARM64
