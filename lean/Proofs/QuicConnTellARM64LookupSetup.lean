import Proofs.QuicConnTellARM64WalkerSites
import Proofs.QuicConnTellARM64LookupExecute
import Proofs.QuicConnTellARM64CopySetup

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

def lookupSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+304,4,[]⟩,
   ⟨b.entry+308,4,[(.write,scratchAt p b 16,8)]⟩,
   ⟨b.entry+312,4,[]⟩,
   ⟨b.entry+316,4,[]⟩,
   ⟨b.entry+320,4,[]⟩]

theorem lookupSetupScope (e : Loaded l a) : Scoped os.profile a.b (lookupSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,scratchAt os.profile a.b 16,8)) (g.cellWrite (inputFit _)))) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {idx : Nat} {m : Bytes} {slots : List (Nat × Address)}

structure LookupArgs (a : Invocation os) (s : Arm64.State) : Prop where
  active : Active a s 324
  table : reg s 0 = (a.b.arena+928)
  index : reg s 1 = (scratchAt os.profile a.b 16)
  output : reg s 2 = (scratchAt os.profile a.b 24)

theorem setupLookup (e : Loaded l a) (act : Active a s 304)
    (ptr : reg s 20 = (StreamFree.word idx))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset os.profile+16+8 ≤ d ∨ d+8 ≤ sharedOffset os.profile+16) :
    ∃ t, Path engine os.profile a.b (lookupSetupLog os.profile a.b) s t ∧
      LookupArgs a t ∧ Installed os.profile a.b m (bytes t.mem)
        ((sharedOffset os.profile+16,StreamFree.word idx)::slots) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.pc = a.b.entry+304 := act.pc
  have addr : s.sp+112 = cell os.profile a.b (sharedOffset os.profile+16) := by
    rw [act.sp];cases os <;> rfl
  have dst : s.sp+120 = scratchAt os.profile a.b 24 := by
    rw [act.sp];cases os <;> rfl
  have wr := g.cellWrite (inputFit os.profile)
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have can := act.frame.write e _ _ wr
  rw [← addr] at can
  have r0 := at_inst304 (s := u0) e act.frame act.live p0
  let u1 := inst304 u0
  change Path engine os.profile a.b [⟨a.b.entry+304,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+308 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst308 (s := u1) e act.frame act.live p1 al can
  let u2 := inst308 u1
  change Path engine os.profile a.b [⟨a.b.entry+308,4,[(.write,s.sp+112,8)]⟩] u1 u2 at r1
  rw [addr] at r1
  have p2 : u2.pc = a.b.entry+312 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨fr,store⟩ := store_at e (s := s) act.frame (t := u2) (w := StreamFree.word idx) wr
    (by rw [← addr,← ptr];rfl)
  have r2 := at_inst312 (s := u2) e fr act.live p2
  let u3 := inst312 u2
  change Path engine os.profile a.b [⟨a.b.entry+312,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+316 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst316 (s := u3) e fr act.live p3
  let u4 := inst316 u3
  change Path engine os.profile a.b [⟨a.b.entry+316,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+320 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst320 (s := u4) e fr act.live p4
  let u5 := inst320 u4
  change Path engine os.profile a.b [⟨a.b.entry+320,4,[]⟩] u4 u5 at r4
  have p5 : u5.pc = a.b.entry+324 := by
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),⟨⟨fr,p5,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,
    congrArg (fun v : Address => v+928) act.arena,addr,dst⟩,
    bank.push g (inputFit _) (by cases os <;> decide) fresh store⟩

end Quic.ConnTell.ARM64
