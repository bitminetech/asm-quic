import Proofs.QuicConnTellValues
import Proofs.QuicConnTellRISCV64Flags

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.StreamFree.Registered (wordAt written)
variable {record : Address} {m : Bytes} {slots : List (Nat × Address)} {q : Request} {c : Cursor}

def joinFailureLog (b : Buffers) : List Event :=
  [⟨address b.entry 406,fetchWidth (address b.entry 406) 406,[]⟩]

theorem joinFailureScope (e : Loaded l a) : Scoped .linuxRV a.b (joinFailureLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 406)
    (by change 406 + _ ≤ 536;have := (fw 406).2;omega) (fw 406).1 noAccess) ?_
  exact .empty

theorem joinFailure (e : Loaded l a) (act : Active l a s 406)
    (ptr : HasWord s 18 record) :
    ∃ t, Path engine .linuxRV a.b (joinFailureLog a.b) s t ∧
      Active l a t 476 ∧ HasWord t 18 record ∧ bytes a t = bytes a s := by
  obtain ⟨mv,atEnd⟩ := one_jal e act.atSite (dest := 476) (by decide +kernel)
    (inst406 s (e.controls _ act.atSite.frame).2.1) 70 rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep l.actualEntry 406 s (address l.actualEntry 476)
  have path := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 406,fetchWidth (address l.actualEntry 406) 406,[]⟩] s t at path
  rw [← e.located.entry] at path
  refine ⟨t,path,⟨atEnd,?_,?_,?_,?_,?_⟩,jump_keeps ptr (by decide) (by decide),rfl⟩
  all_goals
    apply jump_keeps _ (by decide) (by decide)
    first | exact act.sp | exact act.arena | exact act.actions | exact act.reserve | exact act.connection

def tagLog (b : Buffers) (record : Address) (known : Bool) :=
  if known then closingTagLog b record else failureTagLog b record ++ joinFailureLog b

theorem terminalTag (known : Bool) (e : Loaded l a) (act : Active l a s (if known then 468 else 398))
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 48)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (input : wordAt (bytes a s) (a.b.connection+24) = q.tag) :
    ∃ t, Path engine .linuxRV a.b (tagLog a.b record known) s t ∧
      Active l a t 476 ∧ HasWord t 18 record ∧
      Installed .linuxRV a.b (written m (record+24) q.tag) (bytes a t) slots := by
  cases known
  · obtain ⟨u,path,next,pos,done⟩ := putFailureTag e act ptr room bank input
    obtain ⟨t,step,last,out,mem⟩ := joinFailure e next pos
    exact ⟨t,path.append step,last,out,by rw [mem];exact done⟩
  · exact putClosingTag e act ptr room bank input

def terminalLog (b : Buffers) (record : Address) (known : Bool) :=
  tagLog b record known ++ (reasonLog b record ++ (errorLog b record ++ goneLog b))

theorem terminalScope (e : Loaded l a) (room : RecordRoom a.b record 48) (known : Bool) :
    Scoped .linuxRV a.b (terminalLog a.b record known) := by
  refine Scoped.append ?_ ((reasonScope e room).append ((errorScope e room).append (goneScope e)))
  cases known
  · exact (failureTagScope e room).append (joinFailureScope e)
  · exact closingTagScope e room

theorem terminalFields (known : Bool) (e : Loaded l a) (act : Active l a s (if known then 468 else 398))
    (ptr : HasWord s 18 record) (room : RecordRoom a.b record 48)
    (bank : Installed .linuxRV a.b m (bytes a s) slots) (data : Details a.b m q c) :
    ∃ t, Path engine .linuxRV a.b (terminalLog a.b record known) s t ∧
      Active l a t 504 ∧ Installed .linuxRV a.b (closingFields a.b m record q c) (bytes a t) slots := by
  have g := e.geometry
  obtain ⟨u,r0,a0,p0,b0⟩ := terminalTag known e act ptr room bank (data.installed g bank).tag
  have d0 := data.store g (room.field g (i := 24) (by decide)) q.tag
  obtain ⟨v,r1,a1,p1,b1⟩ := putReason e a0 p0 room b0 (d0.installed g b0).reason
  have d1 := d0.store g (room.field g (i := 32) (by decide)) q.reason
  obtain ⟨w,r2,a2,_,b2⟩ := putError e a1 p1 room b1 (d1.installed g b1).error
  have d2 := d1.store g (room.field g (i := 40) (by decide)) q.error
  obtain ⟨t,r3,last,out⟩ := goneStep e a2 b2 (d2.installed g b2).flags
  exact ⟨t,r0.append (r1.append (r2.append r3)),last,out⟩

end Quic.ConnTell.RISCV64
