import Proofs.QuicStreamNewX86Choice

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

def finalSizeLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 172, 11, [(.write, ptr p (l.base.slot i) + 328, 8)]⟩]

theorem finalSize_field (e : Loaded load a) (k : Building a i 6 s 172) :
    ∃ t, Runs a (finalSizeLog (buffers a) a.input.layout i) s t ∧
      Building a i 7 t 183 := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p43 := c.atPC (off := 172) k.pc
  have fitW : (a.input.layout.base.slot i) + 328 + 8 ≤ (buffers a).extent := by omega
  have dst : s.regs.r13 + 328 = ptr (buffers a) ((a.input.layout.base.slot i) + 328) := by
    have eq : s.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 328
  have grant : inside (buffers a).stateRegion (s.regs.r13 + 328) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : (-1 : Address) = BitVec.ofNat 64 (noBlock) := by
    rfl
  let u44 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.r13+328) (-1), rip := s.rip+11}
  have r43 := site43 e p43
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u44) (w := -1) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : noBlock < 2^64 := by decide
  obtain ⟨view,spill⟩ := c.stored e (t := u44) fitW bound mem
  have p44 : At a u44 183 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 11 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have path := r43
  have storeAddr : s.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p43.pc,storeAddr] at path
  exact ⟨u44,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p44.pc,k.conn,k.slot⟩⟩

def receiveLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 183, 7, [(.read, p.state + 128, 8)]⟩,
   ⟨p.entry + 190, 7, [(.write, ptr p (l.base.slot i) + 336, 8)]⟩]

theorem receive_field (e : Loaded load a) (k : Building a i 7 s 183) :
    ∃ t, Runs a (receiveLog (buffers a) a.input.layout i) s t ∧
      Building a i 8 t 197 := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p44 := c.atPC (off := 183) k.pc
  have limit := room.metadata
  have fitR : 128 + 8 ≤ (buffers a).extent := by omega
  have read := c.read e fitR
  rw [k.before (by omega)] at read
  let u45 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+128)}, rip := s.rip+7}
  have r44 := site44 e p44
  have p45 : At a u45 190 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 336 + 8 ≤ (buffers a).extent := by omega
  have dst : u45.regs.r13 + 336 = ptr (buffers a) ((a.input.layout.base.slot i) + 336) := by
    have eq : u45.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 336
  have grant : inside (buffers a).stateRegion (u45.regs.r13 + 336) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u45.regs.rax = BitVec.ofNat 64 (readLE (original a) 128 8) := by
    change s.mem.readSize .q (s.regs.r15 + 128) = _
    rw [c.state]; exact read
  let u46 : Cpu := {u45 with mem := u45.mem.writeSize .q (u45.regs.r13+336) u45.regs.rax, rip := u45.rip+7}
  have r45 := site45 e p45
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u46) (w := u45.regs.rax) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : readLE (original a) 128 8 < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u46) fitW bound mem
  have p46 : At a u46 197 := by
    refine ⟨?_,c.live,f⟩
    change u45.rip + 7 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  have path := (r44.append r45)
  have storeAddr : u45.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p44.pc,p45.pc,storeAddr,c.state] at path
  exact ⟨u46,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p46.pc,k.conn,k.slot⟩⟩

end Quic.StreamNew.X86_64
