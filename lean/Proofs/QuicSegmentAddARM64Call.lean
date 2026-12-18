import Proofs.QuicSegmentAddARM64Stage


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

open Quic.StreamFree.Registered (Child)

theorem call_target (e : Loaded load a) {edge : Edge} {target : Address}
    {callee : Load os.profile} (child : Child load callee target edge)
    (delta : Address) (eq : (linkMap os.profile).entry + delta = target) :
    (buffers a).entry + delta = callee.actualEntry := by
  have entry : (buffers a).entry = load.actualEntry := e.located.entry
  rw [entry,load.entryIdentity,e.incoming.1,callee.entryIdentity,child.1,child.2.2,← eq]
  ac_rfl

theorem alloc_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 172 + (-49996) = (buffers a).alloc := by
  have h := call_target e e.link.alloc (-49824) (by cases os <;> decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.alloc.symm

structure InCall (a : Invocation os) (s : State) (m : Bytes) (g : Gap) : Prop where
  ready : AllocReady a s
  stage : Staged os.profile a.b (bytes s.mem) m g
  bank : Bank a (bytes s.mem)
  locals : Locals a s g
  out : reg s 19 = a.b.outcome
  state : reg s 27 = a.b.state
  limit : reg s 23 = BitVec.ofNat 64 a.x.request.stop
  position : reg s 21 = BitVec.ofNat 64 g.start
  source : reg s 22 = a.b.data + BitVec.ofNat 64 (a.x.request.source g.start)
  link : reg s 24 = a.b.state + BitVec.ofNat 64 (g.link)
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18
  zero : s.regs.read 31 = a.initial.regs.read 31

end Quic.SegmentAdd.ARM64
