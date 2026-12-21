import Proofs.QuicConnTellRecordCost
import Proofs.QuicConnTellARM64TerminalFields
import Proofs.QuicConnTellCosts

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

variable {record : Address} {m : Bytes} {slots : List (Nat × Address)} {q : Request} {c : Cursor}

def identityLog (b : Buffers) (record : Address) :=
  openingTagLog b record ++ (roleLog b record ++ socketLog b record)

theorem putIdentity (e : Loaded l a) (act : Active a s 172)
    (ptr : reg s 20 = record) (room : RecordRoom a.b record 216)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (data : Details a.b m q c) :
    ∃ t, Path engine os.profile a.b (identityLog a.b record) s t ∧
      Active a t 200 ∧ reg t 20 = record ∧
      Installed os.profile a.b (identityWords m record q) (bytes t.mem) slots ∧
      Details a.b (identityWords m record q) q c := by
  have g := e.geometry
  obtain ⟨u,r0,a0,p0,b0⟩ := putOpeningTag e act ptr room bank (data.installed g bank).tag
  have d0 := data.store g (room.field g (i := 24) (by decide)) q.tag
  obtain ⟨v,r1,a1,p1,b1⟩ := putRole e a0 p0 room b0 (d0.installed g b0).role
  have d1 := d0.store g (room.field g (i := 32) (by decide)) (q.role ^^^ 1)
  obtain ⟨t,r2,a2,p2,b2⟩ := putSocket e a1 p1 room b1 (d1.installed g b1).socket
  have d2 := d1.store g (room.field g (i := 40) (by decide)) q.socket
  exact ⟨t,r0.append (r1.append r2),a2,p2,b2,d2⟩

def openingLog (a : Invocation os) (rest : Children Arm64.State) (record : Address) (n : Nat) :
    List (Observation (copyChildren a rest).Log) :=
  ((identityLog a.b record ++ socketArgsLog os.profile a.b).map Observation.step) ++
    copyLog a rest (socketMove a.b record) 32 ++
    ((keySizeLog a.b record ++ keyArgsLog os.profile a.b).map Observation.step) ++
    copyLog a rest (keyMove a.b record) n ++ (announcedLog a.b).map Observation.step

theorem fillOpening (e : Loaded l a) (z : CopyImage a) (rest : Children Arm64.State)
    (act : Active a s 172) (ptr : reg s 20 = record)
    (room : RecordRoom a.b record 216) (fresh : CopySpace os.profile slots)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (data : Details a.b m q c) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest) (openingLog a rest record q.key.length) s t ∧
      Active a t 268 ∧
      Installed os.profile a.b (openingFields a.b m record q c) (bytes t.mem) slots ∧
      (copyEvents a (socketMove a.b record) 32).length ≤ 7*32+9 ∧
      (copyEvents a (keyMove a.b record) q.key.length).length ≤ 7*q.key.length+9 := by
  have g := e.geometry
  obtain ⟨u,r0,a0,p0,b0,d0⟩ := putIdentity e act ptr room bank data
  obtain ⟨v,r1,a1,p1,b1⟩ := socketArgs e a0 p0 b0 fresh
  have scope := (openingTagScope e room).append ((roleScope e room).append (socketScope e room))
  have path := Route.block (c := copyChildren a rest) (r0.append r1) (scope.append (socketArgsScope e))
  obtain ⟨w,r2,a2,b2,p2,h2⟩ := publishCopy e z rest a1 (room.socket g) b1 p1
  have after : Installed os.profile a.b (withAddress a.b m record q) (bytes w.mem) slots :=
    b2.forget (fun _ h => .tail _ h)
  have d2 := d0.copy g (room.socket g)
  obtain ⟨x,r3,a3,p3,len,b3⟩ := putKeySize e a2 p2 room after (d2.installed g after).key
  have d3 := d2.store g (room.field g (i := 80) (by decide)) (BitVec.ofNat 64 q.key.length)
  obtain ⟨y,r4,a4,p4,b4⟩ := keyArgs e a3 p3 len b3 fresh
  have mid := Route.block (c := copyChildren a rest) (r3.append r4)
    ((keySizeScope e room).append (keyArgsScope e))
  obtain ⟨u5,r5,a5,b5,_,h5⟩ := publishCopy e z rest a4 (room.key g data.small) b4 p4
  have before : Installed os.profile a.b (withKey a.b m record q) (bytes u5.mem) slots :=
    b5.forget (fun _ h => .tail _ h)
  have d5 := d3.copy g (room.key g data.small)
  obtain ⟨t,r6,a6,b6⟩ := announcedStep e a5 before (d5.installed g before).flags
  exact ⟨t,(((path.append r2).append mid).append r5).append (.block r6 (announcedScope e)),
    a6,b6,h2,h5⟩

theorem openingCost (a : Invocation os) (rest : Children Arm64.State) (record : Address) (n : Nat)
    (weight : rest.Log → Nat) (size : n ≤ 128)
    (first : (copyEvents a (socketMove a.b record) 32).length ≤ 7*32+9)
    (second : (copyEvents a (keyMove a.b record) n).length ≤ 7*n+9) :
    cost (Sum.elim List.length weight) (openingLog a rest record n) ≤ 1164 := by
  exact copyPairBound weight (identityLog a.b record ++ socketArgsLog os.profile a.b)
    (keySizeLog a.b record ++ keyArgsLog os.profile a.b) (announcedLog a.b)
    (callEvent a.b .copyAddress) (callEvent a.b .copyKey)
    _ _ n (Nat.le_refl _) (show 6 ≤ 8 by decide) (Nat.le_refl _) size first second

end Quic.ConnTell.ARM64
