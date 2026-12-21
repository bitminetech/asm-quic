import Proofs.QuicStreamTellX86Select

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

def sizeDataLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+310,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+315,4,[]⟩,
   ⟨b.entry+319,4,[]⟩]

theorem sizeDataScope (e : Loaded l a) : Scoped os.profile a.b (sizeDataLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 310)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8)) (g.cellWrite (i := 8) (by cases os <;> decide)))) ?_
  refine Scoped.cons (g.observed (d := 315)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 319)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def sizeSlots (n : Nat) (slots : List (Nat × Address)) := (8,BitVec.ofNat 64 n)::slots

def Selected (_t : Cpu) (_n : Nat) : Prop := True

theorem sizeData (e : Loaded l a) {u0 : Cpu} {n : Nat} {off ptr : Address}
    {m : Bytes} {slots : List (Nat × Address)}
    (act : Active a u0 sizePC) (bank : Installed os.profile a.b m (bytes u0.mem) slots)
    (head : HeadReg u0 off) (base : BlockReg u0 ptr)
    (amount : u0.regs.rcx = BitVec.ofNat 64 n)
    (fresh : ∀ d ∈ slots.map Prod.fst, 8+8 ≤ d ∨ d+8 ≤ 8) :
    ∃ t, Path engine os.profile a.b (sizeDataLog os.profile a.b) u0 t ∧
      Active a t (tagPC .data) ∧ Installed os.profile a.b m (bytes t.mem) (sizeSlots n slots) ∧
      HeadReg t off ∧ BlockReg t ptr ∧ Selected t n ∧ t.regs.rsi = BitVec.ofNat 64 (dataBytes n) := by
  have p0 : u0.rip = a.b.entry+310 := act.pc
  have dest : u0.regs.rsp+8 = cell os.profile a.b 8 := by rw [act.sp];rfl
  have r0 := at_inst310 (s := u0) e act.frame act.live p0
  let u1 := inst310 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.write,u0.regs.rsp+8,8)]⟩] u0 u1 at r0
  rw [p0,dest] at r0
  have p1 : u1.rip = a.b.entry+315 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨f1,store⟩ := store_at e act.frame (t := u1) (w := BitVec.ofNat 64 n)
    (e.geometry.cellWrite (i := 8) (by cases os <;> decide)) (by rw [← dest,← amount];rfl)
  have stash := bank.push e.geometry (i := 8) (by cases os <;> decide) (by decide) fresh store
  have r1 := at_inst315 (s := u1) e f1 act.live p1
  let u2 := inst315 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+319 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst319 (s := u2) e f1 act.live p2
  let u3 := inst319 u2
  change Path engine os.profile a.b [⟨u2.rip,4,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+323 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append r2),⟨f1,p3,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.live,act.direction,act.ambient⟩,stash,head,base,trivial,?_⟩
  change (u0.regs.rcx+39) &&& (-8) = _
  rw [amount,dataWord]

end Quic.StreamTell.X86_64
