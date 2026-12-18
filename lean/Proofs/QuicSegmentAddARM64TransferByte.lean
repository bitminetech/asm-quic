import Proofs.QuicSegmentAddARM64Byte
import Proofs.QuicSegmentAddPayload


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


variable {m : Bytes} {g : Gap} {node i : Nat}

structure CopyAt (a : Invocation os) (s : State) (off : Nat) (m : Bytes)
    (g : Gap) (node i written : Nat) : Prop where
  active : Live a s off
  state : reg s 27 = a.b.state
  limit : reg s 23 = BitVec.ofNat 64 a.x.request.stop
  link : reg s 24 = recordPtr a.b node
  locals : Locals a s g
  source : reg s 22 = readPtr a.b a.x.request g i
  dest : reg s 9 = writePtr a.b node i
  count : reg s 10 = BitVec.ofNat 64 (g.length - i)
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
  [⟨b.entry + 216,4,[(.read,readPtr b q g i,1)]⟩,
   ⟨b.entry + 220,4,[(.write,writePtr b node i,1)]⟩]

theorem transferScope (e : Loaded load a) (room : Space a.b a.x.request g node) (lt : i < g.length) :
    Scoped os.profile a.b (transferLog a.b a.x.request g node i) := by
  have geo := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (geo.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,readPtr a.b a.x.request g i,1) from .inr (.inl (room.read e.geometry lt).1)))) ?_
  refine Scoped.cons (geo.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,writePtr a.b node i,1) from .inr (.inl (room.write e.geometry lt).1)))) ?_
  exact Scoped.empty

theorem transfer (e : Loaded load a) (room : Space a.b a.x.request g node) (lt : i < g.length)
    (c : CopyAt a s 216 m g node i i) :
    ∃ t, Runs a (transferLog a.b a.x.request g node i) s t ∧
      CopyAt a t 224 m g node i (i+1) := by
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
  let u55 := op394002cb s
  have r54 := site54 e p (p.frame.read e _ _ (.inr (.inl (by rw [c.source];exact read))))
  have p55 : At a u55 220 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have byte : s.mem.read8 src = x.toBitVec := by rw [bytes_address] at val;exact val
  have loaded : reg u55 11 = x.toBitVec.setWidth 64 := by
    change (s.mem.read8 (reg s 22)).setWidth 64 = _
    rw [c.source,byte]
  let t := op3900012b u55
  have ptr : reg u55 9 = dst := c.dest
  have st := site55 e p55 (p55.frame.write e _ _ (.inr (.inl (by rw [ptr];exact write))))
  obtain ⟨frame,eq⟩ := saveByte (s := u55) (t := t) (x := x) e write p55.frame (by
    change u55.mem.write8 (reg u55 9) ((reg u55 11).setWidth 8) = _
    rw [ptr,loaded]
    simp)
  have pc : At a t 224 := by
    refine ⟨?_,p.live,frame⟩
    change u55.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc];rfl
  obtain ⟨state,same⟩ := room.put e.geometry lt c.arena eq
  have bank := StackBank e h.bank same
  have run := r54.append st
  simp only [observe,List.cons_append,List.nil_append,c.source,ptr] at run
  exact ⟨t,run,⟨pc,h.stack,bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,c.state,c.limit,c.link,
    ⟨c.locals.successor,c.locals.stop⟩,c.source,c.dest,c.count,state⟩

end Quic.SegmentAdd.ARM64
