import Proofs.QuicPeerStreamARM64Holding

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def connectLog (p : Buffers) (os : OS) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 36, 4, [(.read,p.request,16)]⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 44, 4, [(.write,p.localBase os.profile,8)]⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 12 28) :
    ∃ t, Runs a (connectLog (buffers a) os) s t ∧ Control a (original a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 48 ∧
      reg t 0 = a.b.state ∧ reg t 1 = a.b.request ∧
      reg t 20 = BitVec.ofNat 64 a.input.id.val := by
  obtain ⟨view,spill⟩ := c.saving.done
  obtain ⟨first,second,at8⟩ := e.geometry.requestWords
  have fit0 := subvalid e.geometry.event first
  have fit8 := subvalid e.geometry.event second
  have cell := e.geometry.locals
  have state : reg s 0 = a.b.state := Eq.trans (c.kept 0 (by decide)) e.state
  have request : reg s 1 = a.b.request := Eq.trans (c.kept 1 (by decide)) e.request
  have output : reg s 2 = a.b.output := Eq.trans (c.kept 2 (by decide)) e.output
  have sp := c.sp
  have p7 := c.atPC
  let u8 := opaa0003f8 s
  have r7 := site7 e p7
  have p8 : At a u8 32 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.pc + 4 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := opaa0203f7 u8
  have r8 := site8 e p8
  have p9 : At a u9 36 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.pc + 4 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  have req : reg u9 1 = a.b.request := request
  let u10 := opa9405029 u9
  have r9 := site9 e p9 (by rw [req]; exact p9.frame.read e _ _ (.inl first))
    (by rw [req]; exact p9.frame.read e _ _ (.inl second))
  have p10 : At a u10 40 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op8b090313 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have conn : reg u11 9 = BitVec.ofNat 64 a.input.layout.base.conn := by
    change s.mem.read64 (reg s 1) = _
    rw [request,read_word _ _ fit0]
    exact view.owner e.geometry a.input
  have loc : u11.sp + 96 = (buffers a).localBase os.profile :=
    Eq.trans (congrArg (· + 96) sp) (local_address a)
  let u12 := opf90033e9 u11
  have r11 := site11 e p11 (aligned_sp e sp) (by rw [loc]; exact p11.frame.write e _ _ (.inr (.inr cell.1)))
  obtain ⟨frame,mem⟩ := store_at e p11.frame (t := u12) (w := BitVec.ofNat 64 a.input.layout.base.conn)
    (.inr cell.1) (by rw [← loc,← conn]; rfl)
  have view' := view.stack e.geometry (Geometry.inStack cell.1) (BitVec.ofNat 64 a.input.layout.base.conn)
  have spill' := protect_saved e spill (BitVec.ofNat 64 a.input.layout.base.conn)
  have owner := wordWritten (bytes s.mem) ((buffers a).localBase os.profile) (BitVec.ofNat 64 a.input.layout.base.conn)
  change bytes u12.mem = written (bytes s.mem) _ _ at mem
  rw [← mem] at view' spill' owner
  have p12 : At a u12 48 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  refine ⟨u12,?_,⟨frame,view',spill',p12.live,c.vector,c.thread,c.fpsr,⟨c.kept 18 (by decide),rfl⟩,
    sp,state,output,?_,owner⟩,p12.pc,state,request,?_⟩
  · have run := ((((r7.append r8).append r9).append r10).append r11)
    simp only [observe,List.cons_append,List.nil_append,req,loc] at run
    exact run
  · change reg s 0 + reg u11 9 = _
    rw [state,conn]
  · change s.mem.read64 (reg s 1 + 8) = _
    rw [request,read_word _ _ fit8]
    exact view.query e.geometry a.input

end Quic.PeerStream.ARM64
