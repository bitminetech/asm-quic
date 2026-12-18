import Proofs.QuicSegmentAddX86Byte
import Proofs.QuicSegmentAddPayload


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem lowByte (b : UInt8) :
    Value.trunc .b (b.toBitVec.setWidth 64) = b.toBitVec.setWidth 64 := by
  exact (show ∀ v : BitVec 8, Value.trunc .b (v.setWidth 64) = v.setWidth 64 by decide +kernel) _


variable {m : Bytes} {g : Gap} {node i : Nat}

structure CopyAt (a : Invocation os) (s : Cpu) (off : Nat) (m : Bytes)
    (g : Gap) (node i written : Nat) : Prop where
  active : Live a s off
  state : s.regs.r15 = a.b.state
  limit : s.regs.r14 = BitVec.ofNat 64 a.x.request.stop
  link : s.regs.rbp = recordPtr a.b node
  locals : Locals a s g
  source : s.regs.r13 = readPtr a.b a.x.request g i
  dest : s.regs.rcx = writePtr a.b node i
  count : s.regs.rdx = BitVec.ofNat 64 (g.length - i)
  arena : Mirror a.b.extent (view (bytes s.mem) a.b.state) (part a.x g node (allocatedArena m g) written)

theorem StartCopy.start (c : StartCopy a s m g node) :
    CopyAt a s 216 m g node 0 0 := by
  refine ⟨c.iter.active,c.iter.state,c.iter.limit,c.iter.link,c.locals,?_,?_,c.count,?_⟩
  · simp only [readPtr,BitVec.add_zero]
    exact c.iter.source
  · simp only [writePtr,BitVec.add_zero]
    exact c.dest
  · rw [part_zero];exact c.iter.arena

def transferLog (b : Buffers) (q : Request) (g : Gap) (node i : Nat) : List Event :=
  [⟨b.entry + 216,5,[(.read,readPtr b q g i,1)]⟩,
   ⟨b.entry + 221,2,[(.write,writePtr b node i,1)]⟩]

theorem transferScope (e : Loaded load a) (room : Space a.b a.x.request g node) (lt : i < g.length) :
    Scoped os.profile a.b (transferLog a.b a.x.request g node i) := by
  have geo := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (geo.observed (d := 216) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,readPtr a.b a.x.request g i,1) from .inr (.inl (room.read e.geometry lt).1)))) ?_
  refine Scoped.cons (geo.observed (d := 221) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,writePtr a.b node i,1) from .inr (.inl (room.write e.geometry lt).1)))) ?_
  exact Scoped.empty

theorem transfer (e : Loaded load a) (room : Space a.b a.x.request g node) (lt : i < g.length)
    (c : CopyAt a s 216 m g node i i) :
    ∃ t, Runs a (transferLog a.b a.x.request g node i) s t ∧
      CopyAt a t 223 m g node i (i+1) := by
  have h := c.active
  let src := readPtr a.b a.x.request g i
  let dst := writePtr a.b node i
  let x := a.x.data (a.x.request.source g.start + i)
  have read : inside a.b.source src 1 := (room.read e.geometry lt).1
  have write : inside a.b.arena dst 1 := (room.write e.geometry lt).1
  have sample : bytes s.mem src.toNat = x :=
    room.byte e.geometry e.input lt h.atPC.frame.outside
  have val := congrArg UInt8.toBitVec sample
  have p := h.atPC
  let u63 := op490fb64500 s
  have r62 := site62 e p
  have p63 : At a u63 221 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have byte : s.mem.read src = x.toBitVec := by
    simpa [bytes,Quic.HeapFree.X86_64.bytes,src.isLt] using val
  have loaded : u63.regs.rax = x.toBitVec.setWidth 64 := by
    change Value.trunc .b (s.mem.readSize .b s.regs.r13) = _
    have ptr : s.regs.r13 = src := c.source
    rw [ptr]
    simp [Mem.readSize,Mem.readN,Value.trunc,Size.mask,byte]
    exact (show ∀ b : BitVec 8, (b.setWidth 64 &&& 255#64) = b.setWidth 64 by decide +kernel) _
  let t := op8801 u63
  have ptr : u63.regs.rcx = dst := c.dest
  have st := site63 e p63
  obtain ⟨frame,eq⟩ := saveByte (s := u63) (t := t) (x := x) e write p63.frame (by
    change u63.mem.writeSize .b u63.regs.rcx (Value.trunc .b u63.regs.rax) = _
    rw [ptr,loaded,lowByte])
  have pc : At a t 223 := by
    refine ⟨?_,p.live,frame⟩
    change u63.rip + 2 = _
    rw [p63.pc,BitVec.add_assoc];rfl
  obtain ⟨state,same⟩ := room.put e.geometry lt c.arena eq
  have bank := StackBank e h.bank same
  have run := r62.append st
  simp only [observe,List.cons_append,List.nil_append,c.source,ptr,p.pc,p63.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  exact ⟨t,run,⟨pc,h.stack,bank,h.ambient,h.out⟩,c.state,c.limit,c.link,
    StackLocals (s := s) (t := t) e c.locals same,c.source,c.dest,c.count,state⟩

end Quic.SegmentAdd.X86_64
