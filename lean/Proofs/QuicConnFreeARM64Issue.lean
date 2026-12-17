import Proofs.QuicConnFreeARM64Invoke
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

theorem issue_tls (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = position (buffers a) (.tls))
    (read : readLE m (a.input.layout.conn + 2032) 8 = off) :
    ∃ t, Runs a (tlsCall (buffers a) a.input.layout) s t ∧ Parked a t .tls off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have p0 := c.atPC (off := 40) pc
  have fit : a.input.layout.conn + 2032 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 := opf943fa60 s
  have eq : reg s 19 + 2032 = ptr (buffers a) (a.input.layout.conn + 2032) := by
    rw [c.conn]
    exact ptr_add _ _ 2032
  have loaded : reg u1 0 = BitVec.ofNat 64 off := by
    change s.mem.read64 (reg s 19 + 2032) = _
    rw [eq,c.read e fit,read]
  have r0 := site10 e p0 (by rw [eq]; exact c.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have p1 : At a u1 44 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_tls e ctl p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp only [observe] at run
  rw [c.conn] at run
  exact run

theorem issue_history (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = position (buffers a) (.history))
    (arg : reg s 0 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a (historyCall (buffers a)) s t ∧ Parked a t .history off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  exact invoke_history e c pc arg small

theorem issue_ring (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = position (buffers a) (.ring))
    (arg : reg s 22 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a (ringCall (buffers a)) s t ∧ Parked a t .ring off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have p0 := c.atPC (off := 104) pc
  let u1 := opaa1603e0 s
  have loaded : reg u1 0 = BitVec.ofNat 64 off := arg
  have r0 := site26 e p0
  have p1 : At a u1 108 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_ring e ctl p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp only [observe] at run

  exact run

theorem issue_token (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = position (buffers a) (.token))
    (read : readLE m (a.input.layout.conn + 328) 8 = off) :
    ∃ t, Runs a (tokenCall (buffers a) a.input.layout) s t ∧ Parked a t .token off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have p0 := c.atPC (off := 124) pc
  have fit : a.input.layout.conn + 328 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 := opf940a660 s
  have eq : reg s 19 + 328 = ptr (buffers a) (a.input.layout.conn + 328) := by
    rw [c.conn]
    exact ptr_add _ _ 328
  have loaded : reg u1 0 = BitVec.ofNat 64 off := by
    change s.mem.read64 (reg s 19 + 328) = _
    rw [eq,c.read e fit,read]
  have r0 := site31 e p0 (by rw [eq]; exact c.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have p1 : At a u1 128 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_token e ctl p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp only [observe] at run
  rw [c.conn] at run
  exact run

theorem issue_tx (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = position (buffers a) (.tx i))
    (ok : i < 3) (field : reg s 20 = ptr (buffers a) (a.input.layout.space i))
    (read : readLE m ((a.input.layout.space i) + 368) 8 = off) :
    ∃ t, Runs a (txCall (buffers a) a.input.layout i) s t ∧ Parked a t .tx off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have p0 := c.atPC (off := 152) pc
  have fit : (a.input.layout.space i) + 368 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 := opf940ba80 s
  have eq : reg s 20 + 368 = ptr (buffers a) ((a.input.layout.space i) + 368) := by
    rw [field]
    exact ptr_add _ _ 368
  have loaded : reg u1 0 = BitVec.ofNat 64 off := by
    change s.mem.read64 (reg s 20 + 368) = _
    rw [eq,c.read e fit,read]
  have r0 := site38 e p0 (by rw [eq]; exact c.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have p1 : At a u1 156 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_tx e ctl i p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp only [observe] at run
  rw [field] at run
  exact run

theorem issue_rx (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = position (buffers a) (.rx i))
    (ok : i < 3) (field : reg s 20 = ptr (buffers a) (a.input.layout.space i))
    (read : readLE m ((a.input.layout.space i) + 392) 8 = off) :
    ∃ t, Runs a (rxCall (buffers a) a.input.layout i) s t ∧ Parked a t .rx off m ∧ reg t 20 = reg s 20 ∧ reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have p0 := c.atPC (off := 172) pc
  have fit : (a.input.layout.space i) + 392 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 := opf940c680 s
  have eq : reg s 20 + 392 = ptr (buffers a) ((a.input.layout.space i) + 392) := by
    rw [field]
    exact ptr_add _ _ 392
  have loaded : reg u1 0 = BitVec.ofNat 64 off := by
    change s.mem.read64 (reg s 20 + 392) = _
    rw [eq,c.read e fit,read]
  have r0 := site43 e p0 (by rw [eq]; exact c.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have p1 : At a u1 176 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_rx e ctl i p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp only [observe] at run
  rw [field] at run
  exact run

end Quic.ConnFree.ARM64
