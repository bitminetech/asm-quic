import Proofs.QuicStreamTellARM64Select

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

def sizeDataLog (b : Buffers) : List Event :=
  [⟨b.entry+316,4,[]⟩,
   ⟨b.entry+320,4,[]⟩]

theorem sizeDataScope (e : Loaded l a) : Scoped os.profile a.b (sizeDataLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def sizeSlots (_n : Nat) (slots : List (Nat × Address)) := slots

def Selected (t : Arm64.State) (n : Nat) : Prop := reg t 24 = BitVec.ofNat 64 n

theorem sizeData (e : Loaded l a) {u0 : Arm64.State} {n : Nat} {off ptr : Address}
    {m : Bytes} {slots : List (Nat × Address)}
    (act : Active a u0 sizePC) (bank : Installed os.profile a.b m (bytes u0.mem) slots)
    (head : HeadReg u0 off) (base : BlockReg u0 ptr)
    (amount : reg u0 24 = BitVec.ofNat 64 n) :
    ∃ t, Path engine os.profile a.b (sizeDataLog a.b) u0 t ∧
      Active a t (tagPC .data) ∧ Installed os.profile a.b m (bytes t.mem) (sizeSlots n slots) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Selected t n ∧ reg t 1 = BitVec.ofNat 64 (dataBytes n) := by
  have p0 : u0.pc = a.b.entry+316 := act.pc
  have r0 := at_inst316 (s := u0) e act.frame act.live p0
  let u1 := inst316 u0
  change Path engine os.profile a.b [⟨a.b.entry+316,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+320 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst320 (s := u1) e act.frame act.live p1
  let u2 := inst320 u1
  change Path engine os.profile a.b [⟨a.b.entry+320,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+324 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append r1,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.freed,act.live,act.vectors,act.platform⟩,bank,head,base,amount,?_⟩
  change (reg u0 24+39) &&& (-8) = _
  rw [amount,dataWord]

end Quic.StreamTell.ARM64
