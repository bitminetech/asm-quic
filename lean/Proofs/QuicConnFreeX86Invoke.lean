import Proofs.QuicConnFreeX86Call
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

theorem invoke_tls (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 30) (arg : s.regs.rdi = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((tlsCall (buffers a) a.input.layout).drop 1) s t ∧
      Parked a t .tls off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have cell := releaseCell_fit e
  have p0 : At a s 30 := c.atPC pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi, rip := s.rip+5}
  have place : s.regs.rsp + 48 = releaseCell (buffers a) := congrArg (· + 48) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 48) 8 :=
    place.symm ▸ cell.write
  have r0 := site11 e p0
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := s.regs.rdi) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 35 := by
    refine ⟨?_,c.live,f1⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with rsi := u1.regs.rsp + 48}, rip := u1.rip+5}
  have r1 := site12 e p1
  have p2 : At a u2 40 := by
    refine ⟨?_,c.live,f1⟩
    change u1.rip + 5 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 : Cpu := {u2 with regs := {u2.regs with rdi := u2.regs.r15}, rip := u2.rip+3}
  have r2 := site13 e p2
  have p3 : At a u3 43 := by
    refine ⟨?_,c.live,f1⟩
    change u2.rip + 3 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 : Cpu := {u3 with regs := {u3.regs with rsp := u3.regs.rsp-8}, mem := u3.mem.writeSize .q (u3.regs.rsp-8) (u3.rip+5), rip := u3.rip+5+(-39456)}
  have target : u3.rip+5+(-39456) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact tls_target e
  have ret : u3.rip + 5 = (heapArgs (buffers a) .tls).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site14 e p3 (by
    rw [target]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (e.geometry.site .heap (d := 0) (by rw [(sizes os (buffers a)).heap]; decide))).2
      |> fun h => by simpa [Part.region,Buffers.callee] using h)
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .tls off m := park e ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  have sp : u3.regs.rsp - 8 = (buffers a).sp - 128 := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase; bv_omega
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,p1.pc,p2.pc,p3.pc,place,sp] at run
  exact run

theorem invoke_history (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 83) (arg : s.regs.rdi = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((historyCall (buffers a)).drop 0) s t ∧
      Parked a t .history off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have cell := releaseCell_fit e
  have p0 : At a s 83 := c.atPC pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi, rip := s.rip+5}
  have place : s.regs.rsp + 48 = releaseCell (buffers a) := congrArg (· + 48) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 48) 8 :=
    place.symm ▸ cell.write
  have r0 := site24 e p0
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := s.regs.rdi) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 88 := by
    refine ⟨?_,c.live,f1⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with rsi := u1.regs.rsp + 48}, rip := u1.rip+5}
  have r1 := site25 e p1
  have p2 : At a u2 93 := by
    refine ⟨?_,c.live,f1⟩
    change u1.rip + 5 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 : Cpu := {u2 with regs := {u2.regs with rdi := u2.regs.r15}, rip := u2.rip+3}
  have r2 := site26 e p2
  have p3 : At a u3 96 := by
    refine ⟨?_,c.live,f1⟩
    change u2.rip + 3 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 : Cpu := {u3 with regs := {u3.regs with rsp := u3.regs.rsp-8}, mem := u3.mem.writeSize .q (u3.regs.rsp-8) (u3.rip+5), rip := u3.rip+5+(-39509)}
  have target : u3.rip+5+(-39509) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact history_target e
  have ret : u3.rip + 5 = (heapArgs (buffers a) .history).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site27 e p3 (by
    rw [target]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (e.geometry.site .heap (d := 0) (by rw [(sizes os (buffers a)).heap]; decide))).2
      |> fun h => by simpa [Part.region,Buffers.callee] using h)
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .history off m := park e ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  have sp : u3.regs.rsp - 8 = (buffers a).sp - 128 := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase; bv_omega
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,p1.pc,p2.pc,p3.pc,place,sp] at run
  exact run

theorem invoke_ring (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 104) (arg : s.regs.rdi = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((ringCall (buffers a)).drop 1) s t ∧
      Parked a t .ring off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have cell := releaseCell_fit e
  have p0 : At a s 104 := c.atPC pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi, rip := s.rip+5}
  have place : s.regs.rsp + 48 = releaseCell (buffers a) := congrArg (· + 48) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 48) 8 :=
    place.symm ▸ cell.write
  have r0 := site29 e p0
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := s.regs.rdi) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 109 := by
    refine ⟨?_,c.live,f1⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with rsi := u1.regs.rsp + 48}, rip := u1.rip+5}
  have r1 := site30 e p1
  have p2 : At a u2 114 := by
    refine ⟨?_,c.live,f1⟩
    change u1.rip + 5 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 : Cpu := {u2 with regs := {u2.regs with rdi := u2.regs.r15}, rip := u2.rip+3}
  have r2 := site31 e p2
  have p3 : At a u3 117 := by
    refine ⟨?_,c.live,f1⟩
    change u2.rip + 3 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 : Cpu := {u3 with regs := {u3.regs with rsp := u3.regs.rsp-8}, mem := u3.mem.writeSize .q (u3.regs.rsp-8) (u3.rip+5), rip := u3.rip+5+(-39530)}
  have target : u3.rip+5+(-39530) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact ring_target e
  have ret : u3.rip + 5 = (heapArgs (buffers a) .ring).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site32 e p3 (by
    rw [target]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (e.geometry.site .heap (d := 0) (by rw [(sizes os (buffers a)).heap]; decide))).2
      |> fun h => by simpa [Part.region,Buffers.callee] using h)
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .ring off m := park e ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  have sp : u3.regs.rsp - 8 = (buffers a).sp - 128 := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase; bv_omega
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,p1.pc,p2.pc,p3.pc,place,sp] at run
  exact run

theorem invoke_token (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 129) (arg : s.regs.rdi = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((tokenCall (buffers a) a.input.layout).drop 1) s t ∧
      Parked a t .token off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have cell := releaseCell_fit e
  have p0 : At a s 129 := c.atPC pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi, rip := s.rip+5}
  have place : s.regs.rsp + 48 = releaseCell (buffers a) := congrArg (· + 48) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 48) 8 :=
    place.symm ▸ cell.write
  have r0 := site34 e p0
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := s.regs.rdi) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 134 := by
    refine ⟨?_,c.live,f1⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with rsi := u1.regs.rsp + 48}, rip := u1.rip+5}
  have r1 := site35 e p1
  have p2 : At a u2 139 := by
    refine ⟨?_,c.live,f1⟩
    change u1.rip + 5 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 : Cpu := {u2 with regs := {u2.regs with rdi := u2.regs.r15}, rip := u2.rip+3}
  have r2 := site36 e p2
  have p3 : At a u3 142 := by
    refine ⟨?_,c.live,f1⟩
    change u2.rip + 3 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 : Cpu := {u3 with regs := {u3.regs with rsp := u3.regs.rsp-8}, mem := u3.mem.writeSize .q (u3.regs.rsp-8) (u3.rip+5), rip := u3.rip+5+(-39555)}
  have target : u3.rip+5+(-39555) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact token_target e
  have ret : u3.rip + 5 = (heapArgs (buffers a) .token).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site37 e p3 (by
    rw [target]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (e.geometry.site .heap (d := 0) (by rw [(sizes os (buffers a)).heap]; decide))).2
      |> fun h => by simpa [Part.region,Buffers.callee] using h)
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .token off m := park e ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  have sp : u3.regs.rsp - 8 = (buffers a).sp - 128 := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase; bv_omega
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,p1.pc,p2.pc,p3.pc,place,sp] at run
  exact run

theorem invoke_tx (e : Loaded load a) (c : Control a m s) (i : Nat)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 167) (arg : s.regs.rdi = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((txCall (buffers a) a.input.layout i).drop 1) s t ∧
      Parked a t .tx off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have cell := releaseCell_fit e
  have p0 : At a s 167 := c.atPC pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi, rip := s.rip+5}
  have place : s.regs.rsp + 48 = releaseCell (buffers a) := congrArg (· + 48) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 48) 8 :=
    place.symm ▸ cell.write
  have r0 := site41 e p0
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := s.regs.rdi) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 172 := by
    refine ⟨?_,c.live,f1⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with rsi := u1.regs.rsp + 48}, rip := u1.rip+5}
  have r1 := site42 e p1
  have p2 : At a u2 177 := by
    refine ⟨?_,c.live,f1⟩
    change u1.rip + 5 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 : Cpu := {u2 with regs := {u2.regs with rdi := u2.regs.r15}, rip := u2.rip+3}
  have r2 := site43 e p2
  have p3 : At a u3 180 := by
    refine ⟨?_,c.live,f1⟩
    change u2.rip + 3 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 : Cpu := {u3 with regs := {u3.regs with rsp := u3.regs.rsp-8}, mem := u3.mem.writeSize .q (u3.regs.rsp-8) (u3.rip+5), rip := u3.rip+5+(-39593)}
  have target : u3.rip+5+(-39593) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact tx_target e
  have ret : u3.rip + 5 = (heapArgs (buffers a) .tx).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site44 e p3 (by
    rw [target]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (e.geometry.site .heap (d := 0) (by rw [(sizes os (buffers a)).heap]; decide))).2
      |> fun h => by simpa [Part.region,Buffers.callee] using h)
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .tx off m := park e ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  have sp : u3.regs.rsp - 8 = (buffers a).sp - 128 := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase; bv_omega
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,p1.pc,p2.pc,p3.pc,place,sp] at run
  exact run

theorem invoke_rx (e : Loaded load a) (c : Control a m s) (i : Nat)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 192) (arg : s.regs.rdi = BitVec.ofNat 64 off) (small : off < 2^64) :
    ∃ t, Runs a ((rxCall (buffers a) a.input.layout i).drop 1) s t ∧
      Parked a t .rx off m ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have cell := releaseCell_fit e
  have p0 : At a s 192 := c.atPC pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.rdi, rip := s.rip+5}
  have place : s.regs.rsp + 48 = releaseCell (buffers a) := congrArg (· + 48) c.sp
  have writable : inside ((buffers a).stackWrite os.profile) (s.regs.rsp + 48) 8 :=
    place.symm ▸ cell.write
  have r0 := site46 e p0
  obtain ⟨f1,m1⟩ := store_at e c.frame (t := u1) (w := s.regs.rdi) (.inr writable) rfl
  rw [place,arg] at m1
  have view : View (buffers a) (bytes u1.mem) m := by
    rw [m1]; exact c.view.stack e.geometry cell.read _
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes u1.mem) := by
    rw [m1]; exact releaseCell_store e c.spill _
  have stored : readLE (bytes u1.mem) (releaseCell (buffers a)).toNat 8 = off := by
    rw [m1]; exact wordWritten_nat small
  have p1 : At a u1 197 := by
    refine ⟨?_,c.live,f1⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with rsi := u1.regs.rsp + 48}, rip := u1.rip+5}
  have r1 := site47 e p1
  have p2 : At a u2 202 := by
    refine ⟨?_,c.live,f1⟩
    change u1.rip + 5 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 : Cpu := {u2 with regs := {u2.regs with rdi := u2.regs.r15}, rip := u2.rip+3}
  have r2 := site48 e p2
  have p3 : At a u3 205 := by
    refine ⟨?_,c.live,f1⟩
    change u2.rip + 3 = _
    rw [p2.pc,BitVec.add_assoc]
    rfl
  let u4 : Cpu := {u3 with regs := {u3.regs with rsp := u3.regs.rsp-8}, mem := u3.mem.writeSize .q (u3.regs.rsp-8) (u3.rip+5), rip := u3.rip+5+(-39618)}
  have target : u3.rip+5+(-39618) = (buffers a).heapEntry := by
    rw [p3.pc]
    exact rx_target e
  have ret : u3.rip + 5 = (heapArgs (buffers a) .rx).continuation := by
    rw [p3.pc,BitVec.add_assoc]
    rfl
  have r3 := site49 e p3 (by
    rw [target]
    exact (e.codeExecutable _ (Part.member .heap _ _) _
      (e.geometry.site .heap (d := 0) (by rw [(sizes os (buffers a)).heap]; decide))).2
      |> fun h => by simpa [Part.region,Buffers.callee] using h)
  have ctl : Control a m u3 := ⟨f1,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩
  have done : Parked a u4 .rx off m := park e ctl c.state place stored ret _ target
  refine ⟨u4,?_,done,rfl,rfl,rfl⟩
  have run := ((r0.append r1).append r2).append r3
  have sp : u3.regs.rsp - 8 = (buffers a).sp - 128 := by
    change s.regs.rsp - 8 = _
    rw [c.sp]; unfold frameBase; bv_omega
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at run
  erw [p0.pc,p1.pc,p2.pc,p3.pc,place,sp] at run
  exact run

end Quic.ConnFree.X86_64
