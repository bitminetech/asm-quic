import Proofs.QuicStreamFreeARM64Obtain
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {i j : Nat} {v : Address}

structure ReadHead (a : Invocation os) (m : Bytes) (s : State) (j : Nat) : Prop where
  control : Control a m s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 180
  wanted : Wanted a s
  link : reg s 9 = (BitVec.ofNat 64 j)

theorem read_head (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 172) (value : s.mem.read64 (outputCell (buffers a)) = (BitVec.ofNat 64 a.input.layout.index))
    (link : readLE m a.input.layout.root 8 = j) :
    ∃ t, Runs a ((compareLog (buffers a) a.input.layout).take 2) s t ∧ ReadHead a m t j := by
  have fit : a.input.layout.root + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    unfold Layout.root; omega
  have p43 : At a s 172 := c.atPC pc
  let u44 := opf94037f6 s
  have r43 := site43 e p43 (aligned_sp e c.sp) (by
    rw [c.sp]
    exact c.frame.read e _ _ (.inr (.inr (outputCell_fit e).read)))
  have p44 : At a u44 176 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  let u45 := opf94446a9 u44
  have base : reg u44 21 = ptr (buffers a) a.input.layout.conn := c.conn
  have field : reg u44 21 + 2184 = ptr (buffers a) a.input.layout.root := by
    rw [base]
    exact ptr_add _ _ 2184
  have r44 := site44 e p44 (by
    rw [field]
    exact p44.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have seen : reg u45 9 = BitVec.ofNat 64 j := by
    change s.mem.read64 (reg u44 21 + 2184) = _
    rw [field,c.read e fit,link]
  have goal : Wanted a u45 := by
    change s.mem.read64 (s.sp+104) = _
    rw [c.sp]; exact value
  refine ⟨u45,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,?_,goal,seen⟩
  · have path := (r43.append r44)
    simp only [observe,c.sp,base,List.cons_append,List.nil_append] at path
    exact path
  · change u44.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl

structure ReadNext (a : Invocation os) (m : Bytes) (s : State) (i j : Nat) : Prop where
  control : Control a m s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 244
  wanted : Wanted a s
  link : reg s 9 = (BitVec.ofNat 64 j)
  slot : reg s 0 = (ptr (buffers a) (a.input.layout.slot i))

theorem read_next (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 232) (value : s.mem.read64 (outputCell (buffers a)) = (BitVec.ofNat 64 (a.input.layout.slot i)))
    (valid : i < a.input.layout.streams) (wanted : Wanted a s)
    (link : readLE m (a.input.layout.next i) 8 = j) :
    ∃ t, Runs a ((nextLog (buffers a) a.input.layout i).take 3) s t ∧ ReadNext a m t i j := by
  have fit : a.input.layout.next i + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.slot i + 352 ≤ (buffers a).extent := a.input.room.slot i valid
    unfold Layout.next; omega
  have p58 : At a s 232 := c.atPC pc
  let u59 := opf94037e0 s
  have r58 := site58 e p58 (aligned_sp e c.sp) (by
    rw [c.sp]
    exact c.frame.read e _ _ (.inr (.inr (outputCell_fit e).read)))
  have p59 : At a u59 236 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  let u60 := op8b000360 u59
  have r59 := site59 e p59
  have p60 : At a u60 240 := by
    refine ⟨?_,c.live,c.frame⟩
    change u59.pc + 4 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  let u61 := opf9400c09 u60
  have base : reg u60 0 = ptr (buffers a) (a.input.layout.slot i) := by
    change reg s 27 + s.mem.read64 (s.sp+104) = _
    rw [c.state,c.sp]
    exact congrArg ((buffers a).state + ·) value
  have field : reg u60 0 + 24 = ptr (buffers a) (a.input.layout.next i) := by
    rw [base]
    exact ptr_add _ _ 24
  have r60 := site60 e p60 (by
    rw [field]
    exact p60.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have seen : reg u61 9 = BitVec.ofNat 64 j := by
    change s.mem.read64 (reg u60 0 + 24) = _
    rw [field,c.read e fit,link]
  have goal : Wanted a u61 := wanted
  refine ⟨u61,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,?_,goal,seen,base⟩
  · have path := ((r58.append r59).append r60)
    simp only [observe,c.sp,base,List.cons_append,List.nil_append] at path
    exact path
  · change u60.pc + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl

end Quic.StreamFree.ARM64
