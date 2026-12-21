import Proofs.QuicConnTellX86WalkerSites
import Proofs.QuicConnTellX86LookupExecute
import Proofs.QuicConnTellX86CopySetup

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

def lookupSetupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+313,3,[]⟩,
   ⟨b.entry+316,5,[(.write,scratchAt p b 16,8)]⟩,
   ⟨b.entry+321,7,[]⟩,
   ⟨b.entry+328,5,[]⟩,
   ⟨b.entry+333,5,[]⟩]

theorem lookupSetupScope (e : Loaded l a) : Scoped os.profile a.b (lookupSetupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 313)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,scratchAt os.profile a.b 16,8)) (g.cellWrite (inputFit _)))) ?_
  refine Scoped.cons (g.observed (d := 321)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 333)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {idx : Nat} {m : Bytes} {slots : List (Nat × Address)}

structure LookupArgs (a : Invocation os) (s : Cpu) : Prop where
  active : Active a s 338
  table : s.regs.rdi = (a.b.arena+928)
  index : s.regs.rsi = (scratchAt os.profile a.b 16)
  output : s.regs.rdx = (scratchAt os.profile a.b 24)

theorem setupLookup (e : Loaded l a) (act : Active a s 313)
    (ptr : s.regs.rbp = (StreamFree.word idx))
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset os.profile+16+8 ≤ d ∨ d+8 ≤ sharedOffset os.profile+16) :
    ∃ t, Path engine os.profile a.b (lookupSetupLog os.profile a.b) s t ∧
      LookupArgs a t ∧ Installed os.profile a.b m (bytes t.mem)
        ((sharedOffset os.profile+16,StreamFree.word idx)::slots) := by
  have g := e.geometry
  let u0 := s
  have p0 : u0.rip = a.b.entry+313 := act.pc
  have addr : s.regs.rsp+48 = cell os.profile a.b (sharedOffset os.profile+16) := by
    rw [act.sp];cases os <;> rfl
  have dst : s.regs.rsp+56 = scratchAt os.profile a.b 24 := by
    rw [act.sp];cases os <;> rfl
  have wr := g.cellWrite (inputFit os.profile)
  have r0 := at_inst313 (s := u0) e act.frame act.live p0
  let u1 := inst313 u0
  change Path engine os.profile a.b [⟨u0.rip,3,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+316 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst316 (s := u1) e act.frame act.live p1
  let u2 := inst316 u1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u1.rip,5,[(.write,s.regs.rsp+48,8)]⟩] u1 u2 at r1
  rw [p1,addr] at r1
  have p2 : u2.rip = a.b.entry+321 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  obtain ⟨fr,store⟩ := store_at e (s := s) act.frame (t := u2) (w := StreamFree.word idx) wr
    (by rw [← addr,← ptr];rfl)
  have r2 := at_inst321 (s := u2) e fr act.live p2
  let u3 := inst321 u2
  change Path engine os.profile a.b [⟨u2.rip,7,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+328 := by
    change u2.rip+7 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst328 (s := u3) e fr act.live p3
  let u4 := inst328 u3
  change Path engine os.profile a.b [⟨u3.rip,5,[]⟩] u3 u4 at r3
  rw [p3] at r3
  have p4 : u4.rip = a.b.entry+333 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst333 (s := u4) e fr act.live p4
  let u5 := inst333 u4
  change Path engine os.profile a.b [⟨u4.rip,5,[]⟩] u4 u5 at r4
  rw [p4] at r4
  have p5 : u5.rip = a.b.entry+338 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),⟨⟨fr,p5,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.direction,act.ambient⟩,
    congrArg (fun v : Address => v+928) act.arena,addr,dst⟩,
    bank.push g (inputFit _) (by cases os <;> decide) fresh store⟩

end Quic.ConnTell.X86_64
