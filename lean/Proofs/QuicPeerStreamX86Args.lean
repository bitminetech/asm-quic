import Proofs.QuicPeerStreamX86Gate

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

theorem head_address (a : Invocation os) :
    a.b.state + BitVec.ofNat 64 a.input.layout.base.conn + 2184 = streamHead a.b a.input.layout := by
  unfold streamHead StreamFree.Layout.root
  rw [BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem result_address (a : Invocation os) :
    frameBase (buffers a) + 8 = a.b.lookupOut os.profile := by
  unfold Buffers.lookupOut
  rw [← local_address a,BitVec.add_assoc]
  rfl

def argsLog (p : Buffers) : List Event :=
  [⟨p.entry + 42, 4, []⟩,
   ⟨p.entry + 46, 7, []⟩,
   ⟨p.entry + 53, 5, []⟩]

theorem args (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 42)
    (state : s.regs.rdi = a.b.state) (req : s.regs.rsi = a.b.request)
    (id : s.regs.rbp = BitVec.ofNat 64 a.input.id.val) :
    ∃ t, Runs a (argsLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧ t.rip = (buffers a).entry + BitVec.ofNat 64 58 ∧
      t.regs.rdi = a.b.state ∧ t.regs.rsi = streamHead a.b a.input.layout ∧
      t.regs.rdx = a.b.request + 8 ∧ t.regs.rcx = a.b.lookupOut os.profile ∧
      t.regs.rbp = BitVec.ofNat 64 a.input.id.val := by
  have p16 := c.atPC (off := 42) pc
  let u17 := op488d5608 s
  have r16 := site16 e p16
  have p17 : At a u17 46 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p16.pc,BitVec.add_assoc]
    rfl
  let u18 := op488db388080000 u17
  have r17 := site17 e p17
  have p18 : At a u18 53 := by
    refine ⟨?_,c.live,c.frame⟩
    change u17.rip + 7 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  let u19 := op488d4c2408 u18
  have r18 := site18 e p18
  have p19 : At a u19 58 := by
    refine ⟨?_,c.live,c.frame⟩
    change u18.rip + 5 = _
    rw [p18.pc,BitVec.add_assoc]
    rfl
  refine ⟨u19,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,p19.pc,state,?_,congrArg (· + 8) req,?_,id⟩
  · have run := ((r16.append r17).append r18)
    simp only [observe,List.cons_append,List.nil_append,p16.pc,p17.pc,p18.pc] at run
    exact run
  · exact Eq.trans (congrArg (· + 2184) c.conn) (head_address a)
  · exact Eq.trans (congrArg (· + 8) c.sp) (result_address a)

end Quic.PeerStream.X86_64
