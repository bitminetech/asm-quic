import Proofs.QuicPeerStreamRISCV64Call

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Looking (a : Invocation) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  state : HasWord s 22 (a.b.state)
  output : HasWord s 21 (a.b.output)
  conn : HasWord s 9 (a.b.state + BitVec.ofNat 64 a.input.layout.base.conn)
  owner : wordAt (bytes a s) ((buffers a).localBase .linuxRV) = BitVec.ofNat 64 a.input.layout.base.conn
  pc : s.regs.get? .PC = some a.b.lookup
  link : s.regs.get? .x1 = some (a.b.lookupRet .linuxRV)
  arg : HasWord s 10 (a.b.state)
  head : HasWord s 11 (streamHead a.b a.input.layout)
  query : HasWord s 12 (a.b.request + 8)
  dest : HasWord s 13 (a.b.lookupOut .linuxRV)
  id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)

theorem child_stack (a : Invocation) :
    frameBase (buffers a) = a.b.childSP .linuxRV := by
  unfold buffers
  rw [frame_eq,Buffers.childSP]
  change _ = _ - 0 <;> bv_omega

theorem lookup_link (e : Loaded load a) :
    a.b.lookupRet .linuxRV = a.calls.lookup.actualCall + 4 := by
  rw [lookupCall e.located e.link e.incoming.1,lookupResume]
  rfl

theorem lookup_offset (a : Invocation) :
    a.b.lookupRet .linuxRV = a.b.entry + BitVec.ofNat 64 72 := by
  rfl

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 68, 4, []⟩]

theorem issue (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 68)) (arg : HasWord s 10 (a.b.state))
    (head : HasWord s 11 (streamHead a.b a.input.layout))
    (query : HasWord s 12 (a.b.request + 8))
    (dest : HasWord s 13 (a.b.lookupOut .linuxRV))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  have p := c.atPC e (off := 68) pc
  obtain ⟨run,atDest,frame,link⟩ := one_call e p (by decide) rfl (-2100) rfl _ (lookup_target e) (lookup_aligned e)
  let t := callStep load.actualEntry 68 a.b.lookup s
  have sp : HasWord t 2 (frameBase (buffers a)) := c.sp.callKeep (by decide)
  rw [child_stack a] at sp
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,sp,
    c.state.callKeep (by decide),c.output.callKeep (by decide),c.conn.callKeep (by decide),
    c.owner,atDest,link,arg.callKeep (by decide),head.callKeep (by decide),
    query.callKeep (by decide),dest.callKeep (by decide),id.callKeep (by decide)⟩⟩
  unfold issueLog
  rw [e.entry]
  simp only [observe,e.width] at run
  exact run

end Quic.PeerStream.RISCV64
