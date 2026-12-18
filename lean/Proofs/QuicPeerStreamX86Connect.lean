import Proofs.QuicPeerStreamX86Holding

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def connectLog (p : Buffers) (os : OS) : List Event :=
  [⟨p.entry + 10, 4, []⟩,
   ⟨p.entry + 14, 3, []⟩,
   ⟨p.entry + 17, 3, []⟩,
   ⟨p.entry + 20, 3, [(.read,p.request,8)]⟩,
   ⟨p.entry + 23, 4, [(.write,p.localBase os.profile,8)]⟩,
   ⟨p.entry + 27, 3, []⟩,
   ⟨p.entry + 30, 4, [(.read,p.request+8,8)]⟩]

theorem connect (e : Loaded load a) (c : Pushed a s 0 10) :
    ∃ t, Runs a (connectLog (buffers a) os) s t ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 34 ∧
      t.regs.rdi = a.b.state ∧ t.regs.rsi = a.b.request ∧
      t.regs.rbp = BitVec.ofNat 64 a.input.id.val := by
  obtain ⟨view,spill⟩ := c.saving.done
  obtain ⟨first,second,at8⟩ := e.geometry.requestWords
  have fit0 := subvalid e.geometry.event first
  have fit8 := subvalid e.geometry.event second
  have cell := e.geometry.locals
  have state : s.regs.rdi = a.b.state := Eq.trans (congrArg (·.rdi) c.regs) e.state
  have request : s.regs.rsi = a.b.request := Eq.trans (congrArg (·.rsi) c.regs) e.request
  have output : s.regs.rdx = a.b.output := Eq.trans (congrArg (·.rdx) c.regs) e.output
  have sp : s.regs.rsp - 40 = frameBase (buffers a) := by
    rw [c.sp,frameBase]; bv_omega
  have p6 := c.atPC
  let u7 := op4883ec28 s
  have r6 := site6 e p6
  have p7 : At a u7 14 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change s.rip + 4 = _
    rw [p6.pc,BitVec.add_assoc]
    rfl
  let u8 := op4989ff u7
  have r7 := site7 e p7
  have p8 : At a u8 17 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u7.rip + 3 = _
    rw [p7.pc,BitVec.add_assoc]
    rfl
  let u9 := op4989d5 u8
  have r8 := site8 e p8
  have p9 : At a u9 20 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u8.rip + 3 = _
    rw [p8.pc,BitVec.add_assoc]
    rfl
  have req : u9.regs.rsi = a.b.request := request
  let u10 := op488b1e u9
  have r9 := site9 e p9
  have p10 : At a u10 23 := by
    refine ⟨?_,c.atPC.live,c.atPC.frame⟩
    change u9.rip + 3 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  have conn : u10.regs.rbx = BitVec.ofNat 64 a.input.layout.base.conn := by
    change s.mem.readSize .q (s.regs.rsi+0) = _
    rw [request,show a.b.request + 0 = a.b.request by bv_omega,read_word _ _ fit0]
    exact view.owner e.geometry a.input
  have loc : u10.regs.rsp + 0 = (buffers a).localBase os.profile :=
    Eq.trans (congrArg (· + 0) sp) (local_address a)
  let u11 := op48891c24 u10
  have r10 := site10 e p10
  obtain ⟨frame,mem⟩ := store_at e p10.frame (t := u11) (w := BitVec.ofNat 64 a.input.layout.base.conn)
    (.inr cell.1) (by rw [← loc,← conn]; rfl)
  have view' := view.stack e.geometry (Geometry.inStack cell.1) (BitVec.ofNat 64 a.input.layout.base.conn)
  have spill' := protect_saved e spill (BitVec.ofNat 64 a.input.layout.base.conn)
  have owner := wordWritten (bytes s.mem) ((buffers a).localBase os.profile) (BitVec.ofNat 64 a.input.layout.base.conn)
  change bytes u11.mem = written (bytes s.mem) _ _ at mem
  rw [← mem] at view' spill' owner
  have p11 : At a u11 27 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u10.rip + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := op4801fb u11
  have r11 := site11 e p11
  have p12 : At a u12 30 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u11.rip + 3 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op488b6e08 u12
  have r12 := site12 e p12
  have p13 : At a u13 34 := by
    refine ⟨?_,c.atPC.live,frame⟩
    change u12.rip + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  refine ⟨u13,?_,⟨frame,view',spill',p13.live,c.ambient,
    sp,state,output,?_,owner⟩,p13.pc,state,request,?_⟩
  · have run := ((((((r6.append r7).append r8).append r9).append r10).append r11).append r12)
    simp only [observe,List.cons_append,List.nil_append,p6.pc,p7.pc,p8.pc,p9.pc,p10.pc,p11.pc,p12.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,req,loc,Bool.false_eq_true,if_false,show ∀ v : Address, v + 0 = v from fun _ => by bv_omega,show u12.regs.rsi = a.b.request from request] at run
    exact run
  · change u10.regs.rbx + s.regs.rdi = _
    rw [conn,state,BitVec.add_comm]
  · change u11.mem.readSize .q (s.regs.rsi + 8) = _
    rw [request,read_word _ _ fit8]
    exact view'.query e.geometry a.input

end Quic.PeerStream.X86_64
