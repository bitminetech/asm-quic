import Proofs.QuicStreamNewX86StreamIndexRun
import Proofs.QuicStreamNewX86ConnIndexRun

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def pointerLog (p : Buffers) : List Event :=
  [⟨p.entry + 72, 3, []⟩,
   ⟨p.entry + 75, 5, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 80, 3, []⟩,
   ⟨p.entry + 83, 3, []⟩]

structure Located (a : Invocation os) (s : Cpu) (i : Nat) : Prop where
  control : Control a (reserve a.input.layout (original a) i) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 86
  req : s.regs.rbp = (buffers a).offset
  conn : s.regs.rbx = ptr (buffers a) a.input.layout.base.conn
  slot : s.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i)
  offset : s.regs.rax = BitVec.ofNat 64 a.input.layout.base.conn

theorem locate (e : Loaded load a) {i : Nat} (k : Chosen a s i) :
    ∃ t, Runs a (pointerLog (buffers a)) s t ∧ Located a t i := by
  let c := k.control
  have out := outputCell_fit e
  have p19 := c.atPC (off := 72) k.pc
  have loc : s.regs.rsp + 40 = outputCell (buffers a) := congrArg (· + 40) c.sp
  have read : s.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 (i * StreamAt.stride) :=
    (read_word _ _ out.fit).trans k.output
  let u20 : Cpu := {s with regs := {s.regs with rbx := s.regs.rbx+s.regs.r15}, flags := Flags.add .q s.regs.rbx s.regs.r15 s.flags, rip := s.rip+3}
  have r19 := site19 e p19
  have p20 : At a u20 75 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  let u21 : Cpu := {u20 with regs := {u20.regs with r13 := u20.regs.r13+(u20.mem.readSize .q (u20.regs.rsp+40))}, flags := Flags.add .q u20.regs.r13 (u20.mem.readSize .q (u20.regs.rsp+40)) u20.flags, rip := u20.rip+5}
  have r20 := site20 e p20
  have p21 : At a u21 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change u20.rip + 5 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 : Cpu := {u21 with regs := {u21.regs with rax := u21.regs.rbx}, rip := u21.rip+3}
  have r21 := site21 e p21
  have p22 : At a u22 83 := by
    refine ⟨?_,c.live,c.frame⟩
    change u21.rip + 3 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 : Cpu := {u22 with regs := {u22.regs with rax := u22.regs.rax-u22.regs.r15}, flags := Flags.sub .q u22.regs.rax u22.regs.r15 u22.flags, rip := u22.rip+3}
  have r22 := site22 e p22
  have p23 : At a u23 86 := by
    refine ⟨?_,c.live,c.frame⟩
    change u22.rip + 3 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  have path := (((r19.append r20).append r21).append r22)
  have owner : u23.regs.rbx = ptr (buffers a) a.input.layout.base.conn := by
    change s.regs.rbx + s.regs.r15 = _
    rw [k.conn,c.state,BitVec.add_comm]; rfl
  have ptrSlot : u23.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := by
    change s.regs.r13 + s.mem.readSize .q (s.regs.rsp + 40) = _
    rw [k.base,loc,read]
    exact ptr_add _ _ _
  have offset : u23.regs.rax = BitVec.ofNat 64 a.input.layout.base.conn := by
    change u23.regs.rbx - s.regs.r15 = _
    rw [owner,c.state,ptr]
    bv_omega
  have stack : u20.regs.rsp + 40 = outputCell (buffers a) := loc
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p19.pc,p20.pc,p21.pc,p22.pc,stack] at path
  exact ⟨u23,path,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state⟩,p23.pc,k.req,owner,ptrSlot,offset⟩⟩

end Quic.StreamNew.X86_64
