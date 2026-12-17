import Proofs.QuicStreamNewX86Owner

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

set_option maxHeartbeats 360000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem tagBound (a : Invocation os) : (StreamNew.decode (request a)).tag < 2^64 := by
  simp only [StreamNew.decode]
  exact eight_bound _ 16

theorem idBound (a : Invocation os) : (StreamNew.decode (request a)).id < 2^64 := by
  simp only [StreamNew.decode]
  exact eight_bound _ 8

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def identityLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 128, 4, [(.read, p.offset + 8, 8)]⟩,
   ⟨p.entry + 132, 4, [(.write, ptr p (l.base.slot i) + 32, 8)]⟩]

theorem identity_field (e : Loaded load a) (k : Building a i 2 s 128)
    (req : s.regs.rbp = (buffers a).offset) :
    ∃ t, Runs a (identityLog (buffers a) a.input.layout i) s t ∧
      Building a i 3 t 136 ∧ t.regs.rbp = (buffers a).offset ∧ t.regs.rdx = BitVec.ofNat 64 ((StreamNew.decode (request a)).id) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p32 := c.atPC (off := 128) k.pc
  let u33 : Cpu := {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbp+8)}, rip := s.rip+4}
  have r32 := site32 e p32
  have p33 : At a u33 132 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 32 + 8 ≤ (buffers a).extent := by omega
  have dst : u33.regs.r13 + 32 = ptr (buffers a) ((a.input.layout.base.slot i) + 32) := by
    have eq : u33.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 32
  have grant : inside (buffers a).stateRegion (u33.regs.r13 + 32) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u33.regs.rdx = BitVec.ofNat 64 ((StreamNew.decode (request a)).id) := by
    change s.mem.readSize .q (s.regs.rbp + 8) = _
    rw [req]
    simp only [StreamNew.decode]
    exact request_word e c.frame (d := 8) (by decide)
  let u34 : Cpu := {u33 with mem := u33.mem.writeSize .q (u33.regs.r13+32) u33.regs.rdx, rip := u33.rip+4}
  have r33 := site33 e p33
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u34) (w := u33.regs.rdx) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : (StreamNew.decode (request a)).id < 2^64 := idBound a
  obtain ⟨view,spill⟩ := c.stored e (t := u34) fitW bound mem
  have p34 : At a u34 136 := by
    refine ⟨?_,c.live,f⟩
    change u33.rip + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have ident : u33.regs.rdx = BitVec.ofNat 64 ((StreamNew.decode (request a)).id) := val
  have path := (r32.append r33)
  have storeAddr : u33.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p32.pc,p33.pc,storeAddr,req] at path
  exact ⟨u34,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p34.pc,k.conn,k.slot⟩,req,ident⟩

def tagLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 136, 4, [(.read, p.offset + 16, 8)]⟩,
   ⟨p.entry + 140, 4, [(.write, ptr p (l.base.slot i) + 40, 8)]⟩]

theorem tag_field (e : Loaded load a) (k : Building a i 3 s 136)
    (req : s.regs.rbp = (buffers a).offset)
    (id : s.regs.rdx = BitVec.ofNat 64 ((StreamNew.decode (request a)).id)) :
    ∃ t, Runs a (tagLog (buffers a) a.input.layout i) s t ∧
      Building a i 4 t 144 ∧ t.regs.rdx = BitVec.ofNat 64 ((StreamNew.decode (request a)).id) := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p34 := c.atPC (off := 136) k.pc
  let u35 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbp+16)}, rip := s.rip+4}
  have r34 := site34 e p34
  have p35 : At a u35 140 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 40 + 8 ≤ (buffers a).extent := by omega
  have dst : u35.regs.r13 + 40 = ptr (buffers a) ((a.input.layout.base.slot i) + 40) := by
    have eq : u35.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 40
  have grant : inside (buffers a).stateRegion (u35.regs.r13 + 40) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u35.regs.rax = BitVec.ofNat 64 ((StreamNew.decode (request a)).tag) := by
    change s.mem.readSize .q (s.regs.rbp + 16) = _
    rw [req]
    simp only [StreamNew.decode]
    exact request_word e c.frame (d := 16) (by decide)
  let u36 : Cpu := {u35 with mem := u35.mem.writeSize .q (u35.regs.r13+40) u35.regs.rax, rip := u35.rip+4}
  have r35 := site35 e p35
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u36) (w := u35.regs.rax) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : (StreamNew.decode (request a)).tag < 2^64 := tagBound a
  obtain ⟨view,spill⟩ := c.stored e (t := u36) fitW bound mem
  have p36 : At a u36 144 := by
    refine ⟨?_,c.live,f⟩
    change u35.rip + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  have path := (r34.append r35)
  have storeAddr : u35.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p34.pc,p35.pc,storeAddr,req] at path
  exact ⟨u36,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p36.pc,k.conn,k.slot⟩,id⟩

end Quic.StreamNew.X86_64
