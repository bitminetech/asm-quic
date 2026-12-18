import Proofs.QuicAssignIDsX86Scan
import Proofs.QuicPeerStreamX86Repeat
import Proofs.QuicPeerStreamLast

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

variable {m : Bytes} {i : Nat}

def lastSlotLog (p : Buffers) {orig : Bytes} (r : Resources p orig) : List Event :=
  [⟨p.entry + 190, 11, [(.read,connPtr r + 2184,8)]⟩,
   ⟨p.entry + 201, 7, [(.read,p.state + 928,8)]⟩,
   ⟨p.entry + 208, 2, []⟩]

theorem lastSlot (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 190) (zero : s.regs.rax = 0)
    {y : Bytes} {xs : List Nat} (same : Agree a.b.extent (view m a.b.state) y)
    (dir : Directory a.input.layout a.b.extent y (i :: xs)) :
    ∃ t, Runs a (lastSlotLog (buffers a) a.input) s t ∧
      Publish a m t 0 (BitVec.ofNat 64 (a.input.layout.base.slot i)) := by
  obtain ⟨root,table⟩ := lastFields a.input e.geometry c.view same dir
  have ptr : s.regs.rbx = connPtr a.input := c.conn
  have p52 := c.atPC (off := 190) pc
  let u53 := op48698b8808000060010000 s
  have r52 := site52 e p52
  have p53 : At a u53 201 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 11 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have state : u53.regs.r15 = a.b.state := c.state
  let u54 := op49038fa0030000 u53
  have r53 := site53 e p53
  have p54 : At a u54 208 := by
    refine ⟨?_,c.live,c.frame⟩
    change u53.rip + 7 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  have dst : u54.rip+2+7 = a.b.entry + 217 := by rw [p54.pc]; unfold buffers; bv_omega
  have r54 := site54 e p54 (by rw [dst]; exact publish_pc e)
  let t := opeb07 u54
  have read : u53.regs.rcx = BitVec.ofNat 64 i * 352 := by
    change (Value.imulPair .q (s.mem.readSize .q (s.regs.rbx+2184)) 352).1 = _
    rw [ptr,read_word _ _ root.fit,root.read,Quic.AssignIDs.X86_64.strideLow]
  have base : u53.mem.readSize .q (u53.regs.r15 + 928) = BitVec.ofNat 64 a.input.layout.base.table := by
    rw [state,read_word _ _ table.fit]
    exact table.read
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp⟩,c.output,dst,zero,?_⟩
  · have run := (r52.append r53).append r54
    simp only [observe,p52.pc,p53.pc,p54.pc,ptr,state,List.cons_append,List.nil_append,Ea.addr,Ea.offset,
      Regs.get,Size.bytes,Bool.false_eq_true,if_false,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _] at run
    exact run
  · change u53.regs.rcx + u53.mem.readSize .q (u53.regs.r15+928) = _
    rw [read,base,BitVec.add_comm,slotEq]

end Quic.PeerStream.X86_64
