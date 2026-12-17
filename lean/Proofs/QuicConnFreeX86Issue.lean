import Proofs.QuicConnFreeX86Invoke
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

theorem issue_tls (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = position (buffers a) (.tls))
    (read : readLE m (a.input.layout.conn + 2032) 8 = off) :
    ∃ t, Runs a (tlsCall (buffers a) a.input.layout) s t ∧ Parked a t .tls off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have p0 := c.atPC (off := 23) pc
  have fit : a.input.layout.conn + 2032 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 : Cpu := {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbx+2032)}, rip := s.rip+7}
  have eq : s.regs.rbx + 2032 = ptr (buffers a) (a.input.layout.conn + 2032) := by
    rw [c.conn]
    exact ptr_add _ _ 2032
  have loaded : u1.regs.rdi = BitVec.ofNat 64 off := by
    change s.mem.readSize .q (s.regs.rbx + 2032) = _
    rw [eq,c.read e fit,read]
  have r0 := site10 e p0
  have p1 : At a u1 30 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_tls e ctl p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,c.conn] at run
  exact run

theorem issue_history (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = position (buffers a) (.history))
    (arg : s.regs.rdi = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a (historyCall (buffers a)) s t ∧ Parked a t .history off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  exact invoke_history e c pc arg small

theorem issue_ring (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = position (buffers a) (.ring))
    (arg : s.regs.r13 = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a (ringCall (buffers a)) s t ∧ Parked a t .ring off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have p0 := c.atPC (off := 101) pc
  let u1 : Cpu := {s with regs := {s.regs with rdi := s.regs.r13}, rip := s.rip+3}
  have loaded : u1.regs.rdi = BitVec.ofNat 64 off := arg
  have r0 := site28 e p0
  have p1 : At a u1 104 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_ring e ctl p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc] at run
  exact run

theorem issue_token (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = position (buffers a) (.token))
    (read : readLE m (a.input.layout.conn + 328) 8 = off) :
    ∃ t, Runs a (tokenCall (buffers a) a.input.layout) s t ∧ Parked a t .token off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have p0 := c.atPC (off := 122) pc
  have fit : a.input.layout.conn + 328 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 : Cpu := {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbx+328)}, rip := s.rip+7}
  have eq : s.regs.rbx + 328 = ptr (buffers a) (a.input.layout.conn + 328) := by
    rw [c.conn]
    exact ptr_add _ _ 328
  have loaded : u1.regs.rdi = BitVec.ofNat 64 off := by
    change s.mem.readSize .q (s.regs.rbx + 328) = _
    rw [eq,c.read e fit,read]
  have r0 := site33 e p0
  have p1 : At a u1 129 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_token e ctl p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,c.conn] at run
  exact run

theorem issue_tx (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = position (buffers a) (.tx i))
    (ok : i < 3) (field : s.regs.rbp = ptr (buffers a) (a.input.layout.space i))
    (read : readLE m ((a.input.layout.space i) + 368) 8 = off) :
    ∃ t, Runs a (txCall (buffers a) a.input.layout i) s t ∧ Parked a t .tx off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have p0 := c.atPC (off := 160) pc
  have fit : (a.input.layout.space i) + 368 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 : Cpu := {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+368)}, rip := s.rip+7}
  have eq : s.regs.rbp + 368 = ptr (buffers a) ((a.input.layout.space i) + 368) := by
    rw [field]
    exact ptr_add _ _ 368
  have loaded : u1.regs.rdi = BitVec.ofNat 64 off := by
    change s.mem.readSize .q (s.regs.rbp + 368) = _
    rw [eq,c.read e fit,read]
  have r0 := site40 e p0
  have p1 : At a u1 167 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_tx e ctl i p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,field] at run
  exact run

theorem issue_rx (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = position (buffers a) (.rx i))
    (ok : i < 3) (field : s.regs.rbp = ptr (buffers a) (a.input.layout.space i))
    (read : readLE m ((a.input.layout.space i) + 392) 8 = off) :
    ∃ t, Runs a (rxCall (buffers a) a.input.layout i) s t ∧ Parked a t .rx off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have p0 := c.atPC (off := 185) pc
  have fit : (a.input.layout.space i) + 392 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have small : off < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 : Cpu := {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rbp+392)}, rip := s.rip+7}
  have eq : s.regs.rbp + 392 = ptr (buffers a) ((a.input.layout.space i) + 392) := by
    rw [field]
    exact ptr_add _ _ 392
  have loaded : u1.regs.rdi = BitVec.ofNat 64 off := by
    change s.mem.readSize .q (s.regs.rbp + 392) = _
    rw [eq,c.read e fit,read]
  have r0 := site45 e p0
  have p1 : At a u1 192 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  obtain ⟨t,tail,ready,r,saved,ring⟩ := invoke_rx e ctl i p1.pc loaded small
  refine ⟨t,?_,ready,r,saved,ring⟩
  have run := r0.append tail
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,field] at run
  exact run

end Quic.ConnFree.X86_64
