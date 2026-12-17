import Proofs.QuicConnFreeARM64Issue
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

open Quic.HeapFree (allocatedBlock after)

def Cursor (a : Invocation os) (s : State) (i : Nat) : Prop :=
  reg s 20 = ptr (buffers a) (a.input.layout.space i) ∧
  reg s 21 = BitVec.ofNat 64 (3 - i)

def Ring (a : Invocation os) (s : State) : Prop :=
  reg s 22 = BitVec.ofNat 64 a.input.fields.ring ∧ a.input.fields.ring < 2^64

def Locals (a : Invocation os) (s : State) : Phase → Prop
  | .tx i | .rx i | .clear i => Cursor a s i
  | .history => Ring a s ∧ reg s 0 = BitVec.ofNat 64 a.input.fields.history ∧
      a.input.fields.history < 2^64
  | .ring => Ring a s
  | .loop j => reg s 20 = BitVec.ofNat 64 j ∧ j < 2^64
  | _ => True

structure Ready (a : Invocation os) (ph : Phase) (m : Bytes) (s : State) : Prop where
  control : Control a m s
  pc : s.pc = position (buffers a) (ph)
  locals : Locals a s ph

theorem release (e : Loaded load a) {ph next : Phase} {site : Site}
    (c : Ready a ph m s) (h : Heap m a.extent)
    (arg : Argument a.input.layout a.input.fields m ph site i off next)
    (valid : off = 0 ∨ ∃ b, allocatedBlock h off = some b) :
    ∃ t, Runs a (callLog (buffers a) a.input.layout i site ++
        heapLog (heapArgs (buffers a) site) off (shape h)) s t ∧ Ready a next (after h off) t := by
  cases arg with
  | tls read =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_tls e c.control c.pc read
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    trivial
  | history =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_history e c.control c.pc c.locals.2.1 c.locals.2.2
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    exact ⟨z'.trans (z.trans c.locals.1.1),c.locals.1.2⟩
  | ring =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_ring e c.control c.pc c.locals.1 c.locals.2
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    trivial
  | token read =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_token e c.control c.pc read
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    trivial
  | tx ok read =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_tx e c.control c.pc ok c.locals.1 read
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    exact ⟨x'.trans (x.trans c.locals.1),y'.trans (y.trans c.locals.2)⟩
  | rx ok read =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_rx e c.control c.pc ok c.locals.1 read
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    exact ⟨x'.trans (x.trans c.locals.1),y'.trans (y.trans c.locals.2)⟩

end Quic.ConnFree.ARM64
