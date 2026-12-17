import Proofs.QuicStreamNewARM64StreamIndexRun
import Proofs.QuicStreamNewARM64ConnIndexRun

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def pointerLog (p : Buffers) : List Event :=
  [⟨p.entry + 76, 4, [(.read, p.offset, 8)]⟩,
   ⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 84, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩]

structure Located (a : Invocation os) (s : State) (i : Nat) : Prop where
  control : Control a (reserve a.input.layout (original a) i) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 96
  req : reg s 21 = (buffers a).offset
  conn : reg s 19 = ptr (buffers a) a.input.layout.base.conn
  slot : reg s 22 = ptr (buffers a) (a.input.layout.base.slot i)
  offset : reg s 9 = BitVec.ofNat 64 a.input.layout.base.conn

theorem locate (e : Loaded load a) {i : Nat} (k : Chosen a s i) :
    ∃ t, Runs a (pointerLog (buffers a)) s t ∧ Located a t i := by
  let c := k.control
  have out := outputCell_fit e
  have p19 := c.atPC (off := 76) k.pc
  have loc : s.sp + 104 = outputCell (buffers a) := congrArg (· + 104) c.sp
  have read : s.mem.read64 (outputCell (buffers a)) = BitVec.ofNat 64 (i * StreamAt.stride) :=
    (read_word _ _ out.fit).trans k.output

  have arg : reg s 21 + 0 = (buffers a).offset := by rw [k.req]; simp
  have perm : s.mem.canRead (reg s 21 + 0) 8 = true := by
    rw [arg]
    exact c.frame.read e _ _ (.inr (.inl ⟨Nat.le_refl _,show (buffers a).offset.toNat + 8 ≤ (buffers a).offset.toNat + 24 by omega⟩))
  have allowed : s.mem.canRead (s.sp+104) 8 = true := by
    rw [loc]; exact c.frame.read e _ _ (.inr (.inr out.read))
  let u20 := opf94002b3 s
  have r19 := site19 e p19 perm
  have p20 : At a u20 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  let u21 := op8b130373 u20
  have r20 := site20 e p20
  have p21 : At a u21 84 := by
    refine ⟨?_,c.live,c.frame⟩
    change u20.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := opf94037e9 u21
  have r21 := site21 e p21 (aligned_sp e c.sp) allowed
  have p22 : At a u22 88 := by
    refine ⟨?_,c.live,c.frame⟩
    change u21.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := op8b0902d6 u22
  have r22 := site22 e p22
  have p23 : At a u23 92 := by
    refine ⟨?_,c.live,c.frame⟩
    change u22.pc + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := opcb1b0269 u23
  have r23 := site23 e p23
  have p24 : At a u24 96 := by
    refine ⟨?_,c.live,c.frame⟩
    change u23.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  have path := ((((r19.append r20).append r21).append r22).append r23)
  have owner : reg u24 19 = ptr (buffers a) a.input.layout.base.conn := by
    change reg s 27 + s.mem.read64 (reg s 21 + 0) = _
    rw [c.state,arg,offset_input e c.frame]; rfl
  have ptrSlot : reg u24 22 = ptr (buffers a) (a.input.layout.base.slot i) := by
    change reg s 22 + s.mem.read64 (s.sp + 104) = _
    rw [k.base,loc,read]
    exact ptr_add _ _ _
  have offset : reg u24 9 = BitVec.ofNat 64 a.input.layout.base.conn := by
    change reg u24 19 - reg s 27 = _
    rw [owner,c.state,ptr]
    bv_omega
  have stack : u21.sp + 104 = outputCell (buffers a) := loc
  simp only [observe,stack,k.req,List.cons_append,List.nil_append] at path
  exact ⟨u24,path,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p24.pc,k.req,owner,ptrSlot,offset⟩⟩

end Quic.StreamNew.ARM64
