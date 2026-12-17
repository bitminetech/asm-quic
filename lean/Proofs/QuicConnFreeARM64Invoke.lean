import Proofs.QuicConnFreeARM64Call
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

theorem invoke_tls (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 44) (arg : reg s 0 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((tlsCall (buffers a) a.input.layout).drop 1) s t ∧
      Parked a t .tls off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have cell := releaseCell_fit e
  have p0 : At a s 44 := c.atPC pc
  let u1 := opf9003be0 s
  have place : s.sp + 112 = releaseCell (buffers a) := congrArg (· + 112) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.sp + 112) 8 :=
    place.symm ▸ cell.write
  have r0 := site11 e p0 (aligned_sp e c.sp) (Framed.write e c.frame _ _ (.inr writable))
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := reg s 0) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 48 := by
    refine ⟨?_,c.live,f1⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op9101c3e1 u1
  have r1 := site12 e p1
  have p2 : At a u2 52 := by
    refine ⟨?_,c.live,f1⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := opaa1b03e0 u2
  have r2 := site13 e p2
  have p3 : At a u3 56 := by
    refine ⟨?_,c.live,f1⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 := op97ffda2e u3
  have target : u3.pc+(-38728) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact tls_target e
  have ret : u3.pc + 4 = (heapArgs (buffers a) .tls).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site14 e p3
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .tls off m := park ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  simp only [observe,List.cons_append,List.nil_append,place] at run
  exact run

theorem invoke_history (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 88) (arg : reg s 0 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((historyCall (buffers a)).drop 0) s t ∧
      Parked a t .history off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have cell := releaseCell_fit e
  have p0 : At a s 88 := c.atPC pc
  let u1 := opf9003be0 s
  have place : s.sp + 112 = releaseCell (buffers a) := congrArg (· + 112) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.sp + 112) 8 :=
    place.symm ▸ cell.write
  have r0 := site22 e p0 (aligned_sp e c.sp) (Framed.write e c.frame _ _ (.inr writable))
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := reg s 0) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 92 := by
    refine ⟨?_,c.live,f1⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op9101c3e1 u1
  have r1 := site23 e p1
  have p2 : At a u2 96 := by
    refine ⟨?_,c.live,f1⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := opaa1b03e0 u2
  have r2 := site24 e p2
  have p3 : At a u3 100 := by
    refine ⟨?_,c.live,f1⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 := op97ffda23 u3
  have target : u3.pc+(-38772) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact history_target e
  have ret : u3.pc + 4 = (heapArgs (buffers a) .history).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site25 e p3
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .history off m := park ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  simp only [observe,List.cons_append,List.nil_append,place] at run
  exact run

theorem invoke_ring (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 108) (arg : reg s 0 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((ringCall (buffers a)).drop 1) s t ∧
      Parked a t .ring off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have cell := releaseCell_fit e
  have p0 : At a s 108 := c.atPC pc
  let u1 := opf9003be0 s
  have place : s.sp + 112 = releaseCell (buffers a) := congrArg (· + 112) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.sp + 112) 8 :=
    place.symm ▸ cell.write
  have r0 := site27 e p0 (aligned_sp e c.sp) (Framed.write e c.frame _ _ (.inr writable))
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := reg s 0) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 112 := by
    refine ⟨?_,c.live,f1⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op9101c3e1 u1
  have r1 := site28 e p1
  have p2 : At a u2 116 := by
    refine ⟨?_,c.live,f1⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := opaa1b03e0 u2
  have r2 := site29 e p2
  have p3 : At a u3 120 := by
    refine ⟨?_,c.live,f1⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 := op97ffda1e u3
  have target : u3.pc+(-38792) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact ring_target e
  have ret : u3.pc + 4 = (heapArgs (buffers a) .ring).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site30 e p3
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .ring off m := park ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  simp only [observe,List.cons_append,List.nil_append,place] at run
  exact run

theorem invoke_token (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 128) (arg : reg s 0 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((tokenCall (buffers a) a.input.layout).drop 1) s t ∧
      Parked a t .token off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have cell := releaseCell_fit e
  have p0 : At a s 128 := c.atPC pc
  let u1 := opf9003be0 s
  have place : s.sp + 112 = releaseCell (buffers a) := congrArg (· + 112) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.sp + 112) 8 :=
    place.symm ▸ cell.write
  have r0 := site32 e p0 (aligned_sp e c.sp) (Framed.write e c.frame _ _ (.inr writable))
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := reg s 0) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 132 := by
    refine ⟨?_,c.live,f1⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op9101c3e1 u1
  have r1 := site33 e p1
  have p2 : At a u2 136 := by
    refine ⟨?_,c.live,f1⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := opaa1b03e0 u2
  have r2 := site34 e p2
  have p3 : At a u3 140 := by
    refine ⟨?_,c.live,f1⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 := op97ffda19 u3
  have target : u3.pc+(-38812) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact token_target e
  have ret : u3.pc + 4 = (heapArgs (buffers a) .token).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site35 e p3
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .token off m := park ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  simp only [observe,List.cons_append,List.nil_append,place] at run
  exact run

theorem invoke_tx (e : Loaded load a) (c : Control a m s) (i : Nat)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 156) (arg : reg s 0 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((txCall (buffers a) a.input.layout i).drop 1) s t ∧
      Parked a t .tx off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have cell := releaseCell_fit e
  have p0 : At a s 156 := c.atPC pc
  let u1 := opf9003be0 s
  have place : s.sp + 112 = releaseCell (buffers a) := congrArg (· + 112) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.sp + 112) 8 :=
    place.symm ▸ cell.write
  have r0 := site39 e p0 (aligned_sp e c.sp) (Framed.write e c.frame _ _ (.inr writable))
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := reg s 0) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 160 := by
    refine ⟨?_,c.live,f1⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op9101c3e1 u1
  have r1 := site40 e p1
  have p2 : At a u2 164 := by
    refine ⟨?_,c.live,f1⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := opaa1b03e0 u2
  have r2 := site41 e p2
  have p3 : At a u3 168 := by
    refine ⟨?_,c.live,f1⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 := op97ffda12 u3
  have target : u3.pc+(-38840) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact tx_target e
  have ret : u3.pc + 4 = (heapArgs (buffers a) .tx).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site42 e p3
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .tx off m := park ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  simp only [observe,List.cons_append,List.nil_append,place] at run
  exact run

theorem invoke_rx (e : Loaded load a) (c : Control a m s) (i : Nat)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 176) (arg : reg s 0 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((rxCall (buffers a) a.input.layout i).drop 1) s t ∧
      Parked a t .rx off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have cell := releaseCell_fit e
  have p0 : At a s 176 := c.atPC pc
  let u1 := opf9003be0 s
  have place : s.sp + 112 = releaseCell (buffers a) := congrArg (· + 112) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.sp + 112) 8 :=
    place.symm ▸ cell.write
  have r0 := site44 e p0 (aligned_sp e c.sp) (Framed.write e c.frame _ _ (.inr writable))
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := reg s 0) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 180 := by
    refine ⟨?_,c.live,f1⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := op9101c3e1 u1
  have r1 := site45 e p1
  have p2 : At a u2 184 := by
    refine ⟨?_,c.live,f1⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := opaa1b03e0 u2
  have r2 := site46 e p2
  have p3 : At a u3 188 := by
    refine ⟨?_,c.live,f1⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 := op97ffda0d u3
  have target : u3.pc+(-38860) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact rx_target e
  have ret : u3.pc + 4 = (heapArgs (buffers a) .rx).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site47 e p3
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .rx off m := park ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  simp only [observe,List.cons_append,List.nil_append,place] at run
  exact run

end Quic.ConnFree.ARM64
