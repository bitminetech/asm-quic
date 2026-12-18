import Proofs.QuicPeerStreamARM64Repeat
import Proofs.QuicPeerStreamLast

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

variable {m : Bytes} {i : Nat}

def lastSlotLog (p : Buffers) {orig : Bytes} (r : Resources p orig) : List Event :=
  [⟨p.entry + 204, 4, [(.read,connPtr r + 2184,8)]⟩,
   ⟨p.entry + 208, 4, []⟩,
   ⟨p.entry + 212, 4, [(.read,p.state + 928,8)]⟩,
   ⟨p.entry + 216, 4, []⟩,
   ⟨p.entry + 220, 4, []⟩]

theorem lastSlot (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 204) (zero : reg s 0 = 0)
    {y : Bytes} {xs : List Nat} (same : Agree a.b.extent (view m a.b.state) y)
    (dir : Directory a.input.layout a.b.extent y (i :: xs)) :
    ∃ t, Runs a (lastSlotLog (buffers a) a.input) s t ∧
      Publish a m t 0 (BitVec.ofNat 64 (a.input.layout.base.slot i)) := by
  obtain ⟨root,table⟩ := lastFields a.input e.geometry c.view same dir
  have ptr : reg s 19 = connPtr a.input := c.conn
  have p51 := c.atPC (off := 204) pc
  let u52 := opf9444669 s
  have r51 := site51 e p51 (by rw [ptr]; exact c.frame.read e _ _ (.inr (.inl root.insideState)))
  have p52 : At a u52 208 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  let u53 := opd2802c0a u52
  have r52 := site52 e p52
  have p53 : At a u53 212 := by
    refine ⟨?_,c.live,c.frame⟩
    change u52.pc + 4 = _
    rw [p52.pc,BitVec.add_assoc]
    rfl
  have state : reg u53 24 = a.b.state := c.state
  let u54 := opf941d30b u53
  have r53 := site53 e p53 (by rw [state]; exact c.frame.read e _ _ (.inr (.inl table.insideState)))
  have p54 : At a u54 216 := by
    refine ⟨?_,c.live,c.frame⟩
    change u53.pc + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  let u55 := op9b0a2d2a u54
  have r54 := site54 e p54
  have p55 : At a u55 220 := by
    refine ⟨?_,c.live,c.frame⟩
    change u54.pc + 4 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  have r55 := site55 e p55
  let t := op14000003 u55
  have read : reg u54 9 = BitVec.ofNat 64 i := by
    change s.mem.read64 (reg s 19+2184) = _
    rw [ptr,read_word _ _ root.fit,root.read]
  have base : reg u54 11 = BitVec.ofNat 64 a.input.layout.base.table := by
    change u53.mem.read64 (reg u53 24+928) = _
    rw [state,read_word _ _ table.fit]
    exact table.read
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,c.output,?_,zero,?_⟩
  · have run := (((r51.append r52).append r53).append r54).append r55
    simp only [observe,ptr,state,List.cons_append,List.nil_append] at run
    exact run
  · change u55.pc + 12 = _
    rw [p55.pc,BitVec.add_assoc]; rfl
  · change reg u54 11 + reg u54 9 * 352 = _
    rw [base,read,slotEq]

end Quic.PeerStream.ARM64
