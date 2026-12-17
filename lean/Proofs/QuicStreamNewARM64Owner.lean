import Proofs.QuicStreamNewARM64Begin

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def ownerLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 116, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 120, 4, [(.write, ptr p (l.base.slot i) + 8, 8)]⟩]

theorem owner_field (e : Loaded load a) (k : Building a i 0 s 116)
    (req : reg s 21 = (buffers a).offset)
    (got : s.mem.read64 (outputCell (buffers a)) = BitVec.ofNat 64 a.input.layout.owner) :
    ∃ t, Runs a (ownerLog (buffers a) a.input.layout i) s t ∧
      Building a i 1 t 124 ∧ reg t 21 = (buffers a).offset := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p29 := c.atPC (off := 116) k.pc
  have loc : s.sp + 104 = outputCell (buffers a) := congrArg (· + 104) c.sp
  let u30 := opf94037e0 s
  have r29 := site29 e p29 (aligned_sp e c.sp) (by rw [loc]; exact c.frame.read e _ _ (.inr (.inr (outputCell_fit e).read)))
  have p30 : At a u30 120 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 8 + 8 ≤ (buffers a).extent := by omega
  have dst : reg u30 22 + 8 = ptr (buffers a) ((a.input.layout.base.slot i) + 8) := by
    have eq : reg u30 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 8
  have grant : inside (buffers a).stateRegion (reg u30 22 + 8) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : reg u30 0 = BitVec.ofNat 64 (a.input.layout.owner) := by
    change s.mem.read64 (s.sp + 104) = _
    rw [loc,got]
  let u31 := opf90006c0 u30
  have r30 := site30 e p30 (c.frame.write e _ _ (.inl grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u31) (w := reg u30 0) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : a.input.layout.owner < 2^64 := by
    have : a.input.layout.owner < 65536 := Nat.lt_trans a.input.input.bounds.ownerBound a.input.input.bounds.connBound
    omega
  obtain ⟨view,spill⟩ := c.stored e (t := u31) fitW bound mem
  have p31 : At a u31 124 := by
    refine ⟨?_,c.live,f⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have path := (r29.append r30)
  have storeAddr : reg u30 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp only [observe,storeAddr,List.cons_append,List.nil_append,loc] at path
  exact ⟨u31,path,⟨k.ok,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p31.pc,k.conn,k.slot⟩,req⟩

def generationLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 124, 4, [(.read, ptr p l.base.conn, 4)]⟩,
   ⟨p.entry + 128, 4, [(.write, ptr p (l.base.slot i) + 16, 8)]⟩]

theorem generation_field (e : Loaded load a) (k : Building a i 1 s 124)
    (req : reg s 21 = (buffers a).offset) :
    ∃ t, Runs a (generationLog (buffers a) a.input.layout i) s t ∧
      Building a i 2 t 132 ∧ reg t 21 = (buffers a).offset := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p31 := c.atPC (off := 124) k.pc
  have limit := room.connection
  have genFit : a.input.layout.base.conn + 4 ≤ (buffers a).extent := by omega
  have read := c.read4 e genFit
  rw [k.before (by omega)] at read
  let u32 := opb9400269 s
  have r31 := site31 e p31 (by rw [k.conn]; exact c.frame.read e _ _ (.inl (e.geometry.state genFit (by decide))))
  have p32 : At a u32 128 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 16 + 8 ≤ (buffers a).extent := by omega
  have dst : reg u32 22 + 16 = ptr (buffers a) ((a.input.layout.base.slot i) + 16) := by
    have eq : reg u32 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 16
  have grant : inside (buffers a).stateRegion (reg u32 22 + 16) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : reg u32 9 = BitVec.ofNat 64 (readLE (original a) a.input.layout.base.conn 4) := by
    change (s.mem.read32 (reg s 19)).setWidth 64 = _
    rw [k.conn,read]
  let u33 := opf9000ac9 u32
  have r32 := site32 e p32 (c.frame.write e _ _ (.inl grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u33) (w := reg u32 9) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : readLE (original a) a.input.layout.base.conn 4 < 2^64 := by
    have := Quic.StreamDropRx.readLE_bound (original a) a.input.layout.base.conn 4
    omega
  obtain ⟨view,spill⟩ := c.stored e (t := u33) fitW bound mem
  have p33 : At a u33 132 := by
    refine ⟨?_,c.live,f⟩
    change u32.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have path := (r31.append r32)
  have storeAddr : reg u32 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp only [observe,storeAddr,List.cons_append,List.nil_append,k.conn] at path
  exact ⟨u33,path,⟨k.ok,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p33.pc,k.conn,k.slot⟩,req⟩

end Quic.StreamNew.ARM64
