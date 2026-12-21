import Proofs.QuicFrameAckX86RowCheck
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def rowLocateLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+580,4,[]⟩,
   ⟨b.entry+584,4,[(.read,cell os.profile b 0,8)]⟩]

theorem rowLocateScope (e : Loaded l a) : Scoped os.profile a.b (rowLocateLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 580)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 584)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 0,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty

open Quic.OnAck.Registered (pairShift)

open Quic.V3.X86_64 (shifted readShifted)
variable {s : Cpu} {q : Input}

theorem rowShift (act : Active a q s 580) (n : Nat) :
    let t := shifted s .shl .q .rax n 4
    Active a q t 584 ∧ t.mem = s.mem ∧ t.regs.rbp = s.regs.rbp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r8 = s.regs.r8 ∧
      t.regs.r9 = s.regs.r9 ∧ t.regs.rax = s.regs.rax <<< n := by
  intro t
  have mem : t.mem = s.mem := Quic.V3.X86_64.shiftedMemory _ _ _ _ _ _
  have live : t.ms = none := (Quic.V3.X86_64.shiftedRunning _ _ _ _ _ _).trans act.live
  have amb : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    by_cases zero : n = 0 <;> simp [t,shifted,zero,Quic.HeapFree.X86_64.ambient,
      Cpu.undefBit,Cpu.setFlags]
    unfold Flags.shiftFlags
    split <;> rfl
  have frame : Framed a t := by unfold Framed;rw [mem];exact act.frame
  have pc : t.rip = a.b.entry+584 := by
    change s.rip+4 = _
    rw [act.pc,BitVec.add_assoc];rfl
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  have regs : t.regs = {s.regs with rax := s.regs.rax <<< n} := by
    unfold t
    rw [readShifted]
    simp [Value.writeView,Value.trunc,Size.mask,mask,Regs.get,Regs.set]
  refine ⟨⟨frame,pc,?_,?_,?_,?_,?_,live,(congrArg Prod.fst amb).trans act.direction,
    amb.trans act.ambient⟩,mem,?_,?_,?_,?_,?_⟩
  all_goals rw [regs]
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  all_goals rfl

theorem rowLocate (e : Loaded l a) {q : Input} {u0 : Cpu} {index : Nat}
    (act : Active a q u0 580)
    (base : wordAt (bytes u0.mem) (cell os.profile a.b 0) = a.b.work+128)
    (pos : u0.regs.rax = BitVec.ofNat 64 index) :
    ∃ t, Path engine os.profile a.b (rowLocateLog os a.b) u0 t ∧
      Active a q t 588 ∧ bytes t.mem = bytes u0.mem ∧
      t.regs.rax = workAt a.b (rowOffset index) ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 ∧
      t.regs.r9 = u0.regs.r9 ∧
      t.regs.r8 = u0.regs.r8 := by
  have p0 := act.pc
  have r0 := at_inst580 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst580 u0
  obtain ⟨a1,same,cursor,stop,high,low,addr⟩ := rowShift act 4
  change Active a q u1 584 at a1
  change u1.regs.rax = u0.regs.rax <<< 4 at addr
  have mem : u1.mem = u0.mem := same
  have loc : u1.regs.rsp = cell os.profile a.b 0 := by rw [a1.sp];simp [cell]
  have val : u1.mem.readSize .q u1.regs.rsp = a.b.work+128 := by
    rw [loc,mem,read_word _ _ (e.geometry.frameFit (d := 0) (by cases os <;> decide)),base]
  have r1 := at_inst584 (s := u1) e a1.frame a1.live a1.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get,a1.pc] at r1
  let u2 := inst584 u1
  change Path engine os.profile a.b [⟨a.b.entry+584,4,[(.read,u1.regs.rsp,8)]⟩] u1 u2 at r1
  rw [loc] at r1
  have p2 : u2.rip = a.b.entry+588 := by
    change u1.rip+4 = _
    rw [a1.pc,BitVec.add_assoc];rfl
  refine ⟨u2,r0.append r1,⟨a1.frame,p2,a1.sp,a1.arena,a1.work,a1.space,a1.connection,a1.live,a1.direction,a1.ambient⟩,congrArg bytes mem,?_,cursor,stop,low,high⟩
  change u1.regs.rax + u1.mem.readSize .q u1.regs.rsp = _
  rw [addr,pos,pairShift,val,BitVec.add_comm,rowAddress]

end Quic.FrameAck.X86_64
