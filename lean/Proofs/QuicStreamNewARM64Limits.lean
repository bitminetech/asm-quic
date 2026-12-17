import Proofs.QuicStreamNewARM64Choice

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

def finalSizeLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 156, 4, []⟩,
   ⟨p.entry + 160, 4, [(.write, ptr p (l.base.slot i) + 328, 8)]⟩]

theorem finalSize_field (e : Loaded load a) (k : Building a i 5 s 156)
    (test : ConditionHolds .EQ s.pstate = (StreamNew.decode (request a)).pending) :
    ∃ t, Runs a (finalSizeLog (buffers a) a.input.layout i) s t ∧
      Building a i 6 t 164 ∧ ConditionHolds .EQ t.pstate = (StreamNew.decode (request a)).pending := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p39 := c.atPC (off := 156) k.pc
  let u40 := op92800009 s
  have r39 := site39 e p39
  have p40 : At a u40 160 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 328 + 8 ≤ (buffers a).extent := by omega
  have dst : reg u40 22 + 328 = ptr (buffers a) ((a.input.layout.base.slot i) + 328) := by
    have eq : reg u40 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 328
  have grant : inside (buffers a).stateRegion (reg u40 22 + 328) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : reg u40 9 = BitVec.ofNat 64 (noBlock) := by
    rfl
  let u41 := opf900a6c9 u40
  have r40 := site40 e p40 (c.frame.write e _ _ (.inl grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u41) (w := reg u40 9) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : noBlock < 2^64 := by decide
  obtain ⟨view,spill⟩ := c.stored e (t := u41) fitW bound mem
  have p41 : At a u41 164 := by
    refine ⟨?_,c.live,f⟩
    change u40.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have path := (r39.append r40)
  have storeAddr : reg u40 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp only [observe,storeAddr,List.cons_append,List.nil_append] at path
  exact ⟨u41,path,⟨k.ok,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p41.pc,k.conn,k.slot⟩,test⟩

def receiveLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 164, 4, [(.read, p.state + 128, 8)]⟩,
   ⟨p.entry + 168, 4, [(.write, ptr p (l.base.slot i) + 336, 8)]⟩]

theorem receive_field (e : Loaded load a) (k : Building a i 6 s 164)
    (test : ConditionHolds .EQ s.pstate = (StreamNew.decode (request a)).pending) :
    ∃ t, Runs a (receiveLog (buffers a) a.input.layout i) s t ∧
      Building a i 7 t 172 ∧ ConditionHolds .EQ t.pstate = (StreamNew.decode (request a)).pending := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p41 := c.atPC (off := 164) k.pc
  have limit := room.metadata
  have fitR : 128 + 8 ≤ (buffers a).extent := by omega
  have read := c.read e fitR
  rw [k.before (by omega)] at read
  let u42 := opf9404369 s
  have r41 := site41 e p41 (by rw [c.state]; exact c.frame.read e _ _ (.inl (e.geometry.state fitR (by decide))))
  have p42 : At a u42 168 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have fitW : (a.input.layout.base.slot i) + 336 + 8 ≤ (buffers a).extent := by omega
  have dst : reg u42 22 + 336 = ptr (buffers a) ((a.input.layout.base.slot i) + 336) := by
    have eq : reg u42 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 336
  have grant : inside (buffers a).stateRegion (reg u42 22 + 336) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : reg u42 9 = BitVec.ofNat 64 (readLE (original a) 128 8) := by
    change s.mem.read64 (reg s 27 + 128) = _
    rw [c.state]; exact read
  let u43 := opf900aac9 u42
  have r42 := site42 e p42 (c.frame.write e _ _ (.inl grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u43) (w := reg u42 9) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : readLE (original a) 128 8 < 2^64 := eight_bound _ _
  obtain ⟨view,spill⟩ := c.stored e (t := u43) fitW bound mem
  have p43 : At a u43 172 := by
    refine ⟨?_,c.live,f⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have path := (r41.append r42)
  have storeAddr : reg u42 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp only [observe,storeAddr,List.cons_append,List.nil_append,c.state] at path
  exact ⟨u43,path,⟨k.ok,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p43.pc,k.conn,k.slot⟩,test⟩

end Quic.StreamNew.ARM64
