import Proofs.QuicStreamFreeARM64Call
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

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

variable {m : Bytes} {off n : Nat}

theorem send_detach (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 76) (arg : reg s 0 = BitVec.ofNat 64 off)
    (fit : off + 8 ≤ (buffers a).extent) (align : off % 8 = 0)
    (link : readLE m off 8 = n) :
    ∃ t, Runs a (sendRelease (buffers a) a.input.layout off) s t ∧
      Parked a t false off ((Write.mk (a.input.layout.stream + 72) 8 n).apply m) := by
  have bound : a.input.layout.stream + 72 + 8 ≤ (buffers a).extent := by
    have b : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have small : off < 2^64 := by
    have r : (buffers a).state.toNat + (buffers a).extent ≤ 2^64 := e.geometry.stateValid
    omega
  have next : n < 2^64 := by rw [← link]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have cell := releaseCell_fit e
  have _ := align
  let u1 := op8b000369 s
  have p0 : At a s 76 := c.atPC pc
  have r0 := site19 e p0
  let u2 := opf9400129 u1
  have p1 : At a u1 80 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ptr1 : reg u1 9 = ptr (buffers a) off := by
    change reg s 27 + reg s 0 = _
    rw [c.state,arg]; rfl
  have loaded : reg u2 9 = BitVec.ofNat 64 n := by
    change s.mem.read64 (reg u1 9 + 0) = _
    have loc : reg u1 9 + 0 = ptr (buffers a) off := by rw [ptr1]; simp
    rw [loc,c.read e fit,link]
  have r1 := site20 e p1 (Framed.read e p1.frame _ _ (.inl (by
    rw [ptr1]; simpa using e.geometry.state fit (by decide))))
  let u3 := opf9002689 u2
  have p2 : At a u2 84 := by
    refine ⟨?_,c.live,c.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have field : reg u2 20 + 72 = ptr (buffers a) (a.input.layout.stream + 72) := by
    have same : reg u2 20 = ptr (buffers a) a.input.layout.stream := c.stream
    rw [same]; exact ptr_add _ _ 72
  have allow : inside (buffers a).stateRegion (reg u2 20 + 72) 8 := by
    rw [field]; exact e.geometry.state bound (by decide)
  have r2 := site21 e p2 (Framed.write e p2.frame _ _ (.inl allow))
  obtain ⟨f3,m3⟩ := store_at e p2.frame (t := u3) (w := reg u2 9) (.inl allow) rfl
  rw [field,loaded] at m3
  let u4 := opf9003be0 u3
  have p3 : At a u3 88 := by
    refine ⟨?_,c.live,f3⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  have place : u3.sp + 112 = releaseCell (buffers a) :=
    congrArg (· + 112) c.sp
  have savedOff : reg u3 0 = BitVec.ofNat 64 off := arg
  have writable : inside ((buffers a).stackWrite os.profile) (u3.sp + 112) 8 :=
    place.symm ▸ cell.write
  have r3 := site22 e p3 (aligned_sp e c.sp)
    (Framed.write e p3.frame _ _ (.inr writable))
  obtain ⟨f4,m4⟩ := store_at e p3.frame (t := u4) (w := reg u3 0) (.inr writable) rfl
  rw [place,savedOff,m3] at m4
  have mem : bytes u4.mem = written (written (bytes s.mem)
      (ptr (buffers a) (a.input.layout.stream + 72)) (BitVec.ofNat 64 n))
      (releaseCell (buffers a)) (BitVec.ofNat 64 off) := m4
  obtain ⟨view,spill,stored⟩ := c.released e (t := u4) bound next small mem
  let u5 := op9101c3e1 u4
  have p4 : At a u4 92 := by
    refine ⟨?_,c.live,f4⟩
    change u3.pc + 4 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r4 := site23 e p4
  let u6 := opaa1b03e0 u5
  have p5 : At a u5 96 := by
    refine ⟨?_,c.live,f4⟩
    change u4.pc + 4 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  have r5 := site24 e p5
  let u7 := op97ffd2cb u6
  have p6 : At a u6 100 := by
    refine ⟨?_,c.live,f4⟩
    change u5.pc + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  have target : u6.pc+(-46292) = (buffers a).heapEntry := by
    rw [p6.pc]
    exact send_target e
  have ret : u6.pc + 4 = (heapArgs (buffers a) false).continuation := by
    rw [p6.pc,BitVec.add_assoc]
    rfl
  have r6 := site25 e p6
  have ctl : Control a ((Write.mk (a.input.layout.stream + 72) 8 n).apply m) u6 :=
    ⟨f4,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩
  have endState : Parked a u7 false off ((Write.mk (a.input.layout.stream + 72) 8 n).apply m) :=
    park ctl c.state place stored ret _ target
  refine ⟨u7,?_,endState⟩
  have run := ((((((r0.append r1).append r2).append r3).append r4).append r5).append r6)
  simp only [observe,List.cons_append,List.nil_append] at run
  rw [ptr1,show reg u2 20 = ptr (buffers a) a.input.layout.stream from c.stream,place] at run
  exact run

theorem receive_detach (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 116) (arg : reg s 0 = BitVec.ofNat 64 off)
    (fit : off + 8 ≤ (buffers a).extent) (align : off % 8 = 0)
    (link : readLE m off 8 = n) :
    ∃ t, Runs a (receiveRelease (buffers a) a.input.layout off) s t ∧
      Parked a t true off ((Write.mk (a.input.layout.stream + 304) 8 n).apply m) := by
  have bound : a.input.layout.stream + 304 + 8 ≤ (buffers a).extent := by
    have b : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have small : off < 2^64 := by
    have r : (buffers a).state.toNat + (buffers a).extent ≤ 2^64 := e.geometry.stateValid
    omega
  have next : n < 2^64 := by rw [← link]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have cell := releaseCell_fit e
  have _ := align
  let u1 := op8b000369 s
  have p0 : At a s 116 := c.atPC pc
  have r0 := site29 e p0
  let u2 := opf9400129 u1
  have p1 : At a u1 120 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ptr1 : reg u1 9 = ptr (buffers a) off := by
    change reg s 27 + reg s 0 = _
    rw [c.state,arg]; rfl
  have loaded : reg u2 9 = BitVec.ofNat 64 n := by
    change s.mem.read64 (reg u1 9 + 0) = _
    have loc : reg u1 9 + 0 = ptr (buffers a) off := by rw [ptr1]; simp
    rw [loc,c.read e fit,link]
  have r1 := site30 e p1 (Framed.read e p1.frame _ _ (.inl (by
    rw [ptr1]; simpa using e.geometry.state fit (by decide))))
  let u3 := opf9009a89 u2
  have p2 : At a u2 124 := by
    refine ⟨?_,c.live,c.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have field : reg u2 20 + 304 = ptr (buffers a) (a.input.layout.stream + 304) := by
    have same : reg u2 20 = ptr (buffers a) a.input.layout.stream := c.stream
    rw [same]; exact ptr_add _ _ 304
  have allow : inside (buffers a).stateRegion (reg u2 20 + 304) 8 := by
    rw [field]; exact e.geometry.state bound (by decide)
  have r2 := site31 e p2 (Framed.write e p2.frame _ _ (.inl allow))
  obtain ⟨f3,m3⟩ := store_at e p2.frame (t := u3) (w := reg u2 9) (.inl allow) rfl
  rw [field,loaded] at m3
  let u4 := opf9003be0 u3
  have p3 : At a u3 128 := by
    refine ⟨?_,c.live,f3⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  have place : u3.sp + 112 = releaseCell (buffers a) :=
    congrArg (· + 112) c.sp
  have savedOff : reg u3 0 = BitVec.ofNat 64 off := arg
  have writable : inside ((buffers a).stackWrite os.profile) (u3.sp + 112) 8 :=
    place.symm ▸ cell.write
  have r3 := site32 e p3 (aligned_sp e c.sp)
    (Framed.write e p3.frame _ _ (.inr writable))
  obtain ⟨f4,m4⟩ := store_at e p3.frame (t := u4) (w := reg u3 0) (.inr writable) rfl
  rw [place,savedOff,m3] at m4
  have mem : bytes u4.mem = written (written (bytes s.mem)
      (ptr (buffers a) (a.input.layout.stream + 304)) (BitVec.ofNat 64 n))
      (releaseCell (buffers a)) (BitVec.ofNat 64 off) := m4
  obtain ⟨view,spill,stored⟩ := c.released e (t := u4) bound next small mem
  let u5 := op9101c3e1 u4
  have p4 : At a u4 132 := by
    refine ⟨?_,c.live,f4⟩
    change u3.pc + 4 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r4 := site33 e p4
  let u6 := opaa1b03e0 u5
  have p5 : At a u5 136 := by
    refine ⟨?_,c.live,f4⟩
    change u4.pc + 4 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  have r5 := site34 e p5
  let u7 := op97ffd2c1 u6
  have p6 : At a u6 140 := by
    refine ⟨?_,c.live,f4⟩
    change u5.pc + 4 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  have target : u6.pc+(-46332) = (buffers a).heapEntry := by
    rw [p6.pc]
    exact receive_target e
  have ret : u6.pc + 4 = (heapArgs (buffers a) true).continuation := by
    rw [p6.pc,BitVec.add_assoc]
    rfl
  have r6 := site35 e p6
  have ctl : Control a ((Write.mk (a.input.layout.stream + 304) 8 n).apply m) u6 :=
    ⟨f4,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩
  have endState : Parked a u7 true off ((Write.mk (a.input.layout.stream + 304) 8 n).apply m) :=
    park ctl c.state place stored ret _ target
  refine ⟨u7,?_,endState⟩
  have run := ((((((r0.append r1).append r2).append r3).append r4).append r5).append r6)
  simp only [observe,List.cons_append,List.nil_append] at run
  rw [ptr1,show reg u2 20 = ptr (buffers a) a.input.layout.stream from c.stream,place] at run
  exact run

end Quic.StreamFree.ARM64
