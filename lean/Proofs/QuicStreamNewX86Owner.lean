import Proofs.QuicStreamNewX86Begin

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def ownerLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 113, 5, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 118, 4, [(.write, ptr p (l.base.slot i) + 8, 8)]⟩]

theorem owner_field (e : Loaded load a) (k : Building a i 0 s 113)
    (req : s.regs.rbp = (buffers a).offset)
    (got : s.mem.readSize .q (outputCell (buffers a)) = BitVec.ofNat 64 a.input.layout.owner) :
    ∃ t, Runs a (ownerLog (buffers a) a.input.layout i) s t ∧
      Building a i 1 t 122 ∧ t.regs.rbp = (buffers a).offset := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p28 := c.atPC (off := 113) k.pc
  have loc : s.regs.rsp + 40 = outputCell (buffers a) := congrArg (· + 40) c.sp
  let u29 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5}
  have r28 := site28 e p28
  have p29 : At a u29 118 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 8 + 8 ≤ (buffers a).extent := by omega
  have dst : u29.regs.r13 + 8 = ptr (buffers a) ((a.input.layout.base.slot i) + 8) := by
    have eq : u29.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 8
  have grant : inside (buffers a).stateRegion (u29.regs.r13 + 8) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u29.regs.rax = BitVec.ofNat 64 (a.input.layout.owner) := by
    change s.mem.readSize .q (s.regs.rsp + 40) = _
    rw [loc,got]
  let u30 : Cpu := {u29 with mem := u29.mem.writeSize .q (u29.regs.r13+8) u29.regs.rax, rip := u29.rip+4}
  have r29 := site29 e p29
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u30) (w := u29.regs.rax) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : a.input.layout.owner < 2^64 := by
    have : a.input.layout.owner < 65536 := Nat.lt_trans a.input.input.bounds.ownerBound a.input.input.bounds.connBound
    omega
  obtain ⟨view,spill⟩ := c.stored e (t := u30) fitW bound mem
  have p30 : At a u30 122 := by
    refine ⟨?_,c.live,f⟩
    change u29.rip + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have path := (r28.append r29)
  have storeAddr : u29.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p28.pc,p29.pc,storeAddr,loc] at path
  exact ⟨u30,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p30.pc,k.conn,k.slot⟩,req⟩

def generationLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 122, 2, [(.read, ptr p l.base.conn, 4)]⟩,
   ⟨p.entry + 124, 4, [(.write, ptr p (l.base.slot i) + 16, 8)]⟩]

theorem generation_field (e : Loaded load a) (k : Building a i 1 s 122)
    (req : s.regs.rbp = (buffers a).offset) :
    ∃ t, Runs a (generationLog (buffers a) a.input.layout i) s t ∧
      Building a i 2 t 128 ∧ t.regs.rbp = (buffers a).offset := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p30 := c.atPC (off := 122) k.pc
  have limit := room.connection
  have genFit : a.input.layout.base.conn + 4 ≤ (buffers a).extent := by omega
  have read := c.read4 e genFit
  rw [k.before (by omega)] at read
  let u31 : Cpu := {s with regs := {s.regs with rax := Value.trunc .d (s.mem.readSize .d s.regs.rbx)}, rip := s.rip+2}
  have r30 := site30 e p30
  have p31 : At a u31 124 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 16 + 8 ≤ (buffers a).extent := by omega
  have dst : u31.regs.r13 + 16 = ptr (buffers a) ((a.input.layout.base.slot i) + 16) := by
    have eq : u31.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 16
  have grant : inside (buffers a).stateRegion (u31.regs.r13 + 16) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u31.regs.rax = BitVec.ofNat 64 (readLE (original a) a.input.layout.base.conn 4) := by
    change Value.trunc .d (s.mem.readSize .d s.regs.rbx) = _
    rw [k.conn,read]
  let u32 : Cpu := {u31 with mem := u31.mem.writeSize .q (u31.regs.r13+16) u31.regs.rax, rip := u31.rip+4}
  have r31 := site31 e p31
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u32) (w := u31.regs.rax) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : readLE (original a) a.input.layout.base.conn 4 < 2^64 := by
    have := Quic.StreamDropRx.readLE_bound (original a) a.input.layout.base.conn 4
    omega
  obtain ⟨view,spill⟩ := c.stored e (t := u32) fitW bound mem
  have p32 : At a u32 128 := by
    refine ⟨?_,c.live,f⟩
    change u31.rip + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  have path := (r30.append r31)
  have storeAddr : u31.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p30.pc,p31.pc,storeAddr,k.conn] at path
  exact ⟨u32,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p32.pc,k.conn,k.slot⟩,req⟩

end Quic.StreamNew.X86_64
