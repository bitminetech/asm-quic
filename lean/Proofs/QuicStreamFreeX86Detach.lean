import Proofs.QuicStreamFreeX86Call
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 8000000

variable {m : Bytes} {off n : Nat}

theorem send_detach (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 69) (arg : s.regs.rdi = BitVec.ofNat 64 off)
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
  let u2 := op498b043f s
  have p1 : At a s 69 := c.atPC pc
  have ptr1 : s.regs.r15 + s.regs.rdi = ptr (buffers a) off := by
    change s.regs.r15 + s.regs.rdi = _
    rw [c.state,arg]; rfl
  have loaded : u2.regs.rax = BitVec.ofNat 64 n := by
    change s.mem.readSize .q (s.regs.r15 + s.regs.rdi + 0) = _
    have loc : s.regs.r15 + s.regs.rdi + 0 = ptr (buffers a) off := by rw [ptr1]; simp
    rw [loc,c.read e fit,link]
  have r1 := site21 e p1
  let u3 := op48894548 u2
  have p2 : At a u2 73 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have field : u2.regs.rbp + 72 = ptr (buffers a) (a.input.layout.stream + 72) := by
    have same : u2.regs.rbp = ptr (buffers a) a.input.layout.stream := c.stream
    rw [same]; exact ptr_add _ _ 72
  have allow : inside (buffers a).stateRegion (u2.regs.rbp + 72) 8 := by
    rw [field]; exact e.geometry.state bound (by decide)
  have r2 := site22 e p2
  obtain ⟨f3,m3⟩ := store_at e p2.frame (t := u3) (w := u2.regs.rax) (.inl allow) rfl
  rw [field,loaded] at m3
  let u4 := op48897c2430 u3
  have p3 : At a u3 77 := by
    refine ⟨?_,c.live,f3⟩
    change u2.rip + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  have place : u3.regs.rsp + 48 = releaseCell (buffers a) :=
    congrArg (· + 48) c.sp
  have savedOff : u3.regs.rdi = BitVec.ofNat 64 off := arg
  have writable : inside ((buffers a).stackWrite os.profile) (u3.regs.rsp + 48) 8 :=
    place.symm ▸ cell.write
  have r3 := site23 e p3
  obtain ⟨f4,m4⟩ := store_at e p3.frame (t := u4) (w := u3.regs.rdi) (.inr writable) rfl
  rw [place,savedOff,m3] at m4
  have mem : bytes u4.mem = written (written (bytes s.mem)
      (ptr (buffers a) (a.input.layout.stream + 72)) (BitVec.ofNat 64 n))
      (releaseCell (buffers a)) (BitVec.ofNat 64 off) := m4
  obtain ⟨view,spill,stored⟩ := c.released e (t := u4) bound next small mem
  let u5 := op488d742430 u4
  have p4 : At a u4 82 := by
    refine ⟨?_,c.live,f4⟩
    change u3.rip + 5 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r4 := site24 e p4
  let u6 := op4c89ff u5
  have p5 : At a u5 87 := by
    refine ⟨?_,c.live,f4⟩
    change u4.rip + 5 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  have r5 := site25 e p5
  let u7 := ope88148ffff u6
  have p6 : At a u6 90 := by
    refine ⟨?_,c.live,f4⟩
    change u5.rip + 3 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  have target : u6.rip+5+(-46975) = (buffers a).heapEntry := by
    rw [p6.pc]
    exact send_target e
  have ret : u6.rip + 5 = (heapArgs (buffers a) false).continuation := by
    rw [p6.pc,BitVec.add_assoc]
    rfl
  have r6 := site26 e p6 (by
    rw [target]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (e.geometry.site .heap (d := 0) (by rw [(sizes os (buffers a)).heap]; decide))).2
      |> fun h => by simpa [Part.region,Buffers.callee] using h)
  have ctl : Control a ((Write.mk (a.input.layout.stream + 72) 8 n).apply m) u6 :=
    ⟨f4,view,spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩
  have endState : Parked a u7 false off ((Write.mk (a.input.layout.stream + 72) 8 n).apply m) :=
    park e ctl c.state place stored ret _ target
  refine ⟨u7,?_,endState⟩
  have run := (((((r1.append r2).append r3).append r4).append r5).append r6)
  have sp : u6.regs.rsp - 8 = (buffers a).sp - 128 := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase; bv_omega
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal] at run
  erw [p1.pc,p2.pc,p3.pc,p4.pc,p5.pc,p6.pc,ptr1,sp,place,
    show u2.regs.rbp = ptr (buffers a) a.input.layout.stream from c.stream] at run
  exact run

theorem receive_detach (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 109) (arg : s.regs.rdi = BitVec.ofNat 64 off)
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
  let u2 := op498b043f s
  have p1 : At a s 109 := c.atPC pc
  have ptr1 : s.regs.r15 + s.regs.rdi = ptr (buffers a) off := by
    change s.regs.r15 + s.regs.rdi = _
    rw [c.state,arg]; rfl
  have loaded : u2.regs.rax = BitVec.ofNat 64 n := by
    change s.mem.readSize .q (s.regs.r15 + s.regs.rdi + 0) = _
    have loc : s.regs.r15 + s.regs.rdi + 0 = ptr (buffers a) off := by rw [ptr1]; simp
    rw [loc,c.read e fit,link]
  have r1 := site31 e p1
  let u3 := op48898530010000 u2
  have p2 : At a u2 113 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have field : u2.regs.rbp + 304 = ptr (buffers a) (a.input.layout.stream + 304) := by
    have same : u2.regs.rbp = ptr (buffers a) a.input.layout.stream := c.stream
    rw [same]; exact ptr_add _ _ 304
  have allow : inside (buffers a).stateRegion (u2.regs.rbp + 304) 8 := by
    rw [field]; exact e.geometry.state bound (by decide)
  have r2 := site32 e p2
  obtain ⟨f3,m3⟩ := store_at e p2.frame (t := u3) (w := u2.regs.rax) (.inl allow) rfl
  rw [field,loaded] at m3
  let u4 := op48897c2430 u3
  have p3 : At a u3 120 := by
    refine ⟨?_,c.live,f3⟩
    change u2.rip + 7 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  have place : u3.regs.rsp + 48 = releaseCell (buffers a) :=
    congrArg (· + 48) c.sp
  have savedOff : u3.regs.rdi = BitVec.ofNat 64 off := arg
  have writable : inside ((buffers a).stackWrite os.profile) (u3.regs.rsp + 48) 8 :=
    place.symm ▸ cell.write
  have r3 := site33 e p3
  obtain ⟨f4,m4⟩ := store_at e p3.frame (t := u4) (w := u3.regs.rdi) (.inr writable) rfl
  rw [place,savedOff,m3] at m4
  have mem : bytes u4.mem = written (written (bytes s.mem)
      (ptr (buffers a) (a.input.layout.stream + 304)) (BitVec.ofNat 64 n))
      (releaseCell (buffers a)) (BitVec.ofNat 64 off) := m4
  obtain ⟨view,spill,stored⟩ := c.released e (t := u4) bound next small mem
  let u5 := op488d742430 u4
  have p4 : At a u4 125 := by
    refine ⟨?_,c.live,f4⟩
    change u3.rip + 5 = _
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r4 := site34 e p4
  let u6 := op4c89ff u5
  have p5 : At a u5 130 := by
    refine ⟨?_,c.live,f4⟩
    change u4.rip + 5 = _
    rw [p4.pc,BitVec.add_assoc]
    rfl
  have r5 := site35 e p5
  let u7 := ope85648ffff u6
  have p6 : At a u6 133 := by
    refine ⟨?_,c.live,f4⟩
    change u5.rip + 3 = _
    rw [p5.pc,BitVec.add_assoc]
    rfl
  have target : u6.rip+5+(-47018) = (buffers a).heapEntry := by
    rw [p6.pc]
    exact receive_target e
  have ret : u6.rip + 5 = (heapArgs (buffers a) true).continuation := by
    rw [p6.pc,BitVec.add_assoc]
    rfl
  have r6 := site36 e p6 (by
    rw [target]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (e.geometry.site .heap (d := 0) (by rw [(sizes os (buffers a)).heap]; decide))).2
      |> fun h => by simpa [Part.region,Buffers.callee] using h)
  have ctl : Control a ((Write.mk (a.input.layout.stream + 304) 8 n).apply m) u6 :=
    ⟨f4,view,spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩
  have endState : Parked a u7 true off ((Write.mk (a.input.layout.stream + 304) 8 n).apply m) :=
    park e ctl c.state place stored ret _ target
  refine ⟨u7,?_,endState⟩
  have run := (((((r1.append r2).append r3).append r4).append r5).append r6)
  have sp : u6.regs.rsp - 8 = (buffers a).sp - 128 := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase; bv_omega
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Scale.toVal] at run
  erw [p1.pc,p2.pc,p3.pc,p4.pc,p5.pc,p6.pc,ptr1,sp,place,
    show u2.regs.rbp = ptr (buffers a) a.input.layout.stream from c.stream] at run
  exact run

end Quic.StreamFree.X86_64
