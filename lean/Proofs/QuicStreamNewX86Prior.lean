import Proofs.QuicStreamNewX86Limits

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

def priorLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 197, 7, [(.read, ptr p l.base.conn + 2184, 8)]⟩,
   ⟨p.entry + 204, 4, [(.write, ptr p (l.base.slot i) + 24, 8)]⟩]

theorem prior_field (e : Loaded load a) (k : Building a i 8 s 197) :
    ∃ t, Runs a (priorLog (buffers a) a.input.layout i) s t ∧
      Building a i 9 t 208 := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p46 := c.atPC (off := 197) k.pc
  have limit46 := room.connection
  have fit46 : a.input.layout.base.conn + 2184 + 8 ≤ (buffers a).extent := by omega
  have read := c.read e fit46
  rw [k.before (by omega)] at read
  have addr : ptr (buffers a) a.input.layout.base.conn + 2184 = ptr (buffers a) (a.input.layout.base.conn + 2184) := ptr_add _ _ 2184
  let u47 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2184)}, rip := s.rip+7}
  have r46 := site46 e p46
  have p47 : At a u47 204 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 24 + 8 ≤ (buffers a).extent := by omega
  have dst : u47.regs.r13 + 24 = ptr (buffers a) ((a.input.layout.base.slot i) + 24) := by
    have eq : u47.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 24
  have grant : inside (buffers a).stateRegion (u47.regs.r13 + 24) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : u47.regs.rax = BitVec.ofNat 64 (readLE (original a) a.input.layout.base.root 8) := by
    change s.mem.readSize .q (s.regs.rbx + 2184) = _
    rw [k.conn,addr]; exact read
  let u48 : Cpu := {u47 with mem := u47.mem.writeSize .q (u47.regs.r13+24) u47.regs.rax, rip := u47.rip+4}
  have r47 := site47 e p47
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u48) (w := u47.regs.rax) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : readLE (original a) a.input.layout.base.root 8 < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u48) fitW bound mem
  have p48 : At a u48 208 := by
    refine ⟨?_,c.live,f⟩
    change u47.rip + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have path := (r46.append r47)
  have storeAddr : u47.regs.r13 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at path
  erw [p46.pc,p47.pc,storeAddr,k.conn] at path
  exact ⟨u48,path,⟨k.ok,⟨f,view,spill,c.live,c.ambient,c.sp,c.state⟩,p48.pc,k.conn,k.slot⟩⟩

end Quic.StreamNew.X86_64
