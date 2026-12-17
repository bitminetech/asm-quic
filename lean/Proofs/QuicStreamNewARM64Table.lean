import Proofs.QuicStreamNewARM64Request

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

def tableLog (p : Buffers) : List Event :=
  [⟨p.entry + 36, 4, [(.read, p.state + 928, 8)]⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩]

theorem read_table (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 36) (req : reg s 21 = (buffers a).offset) :
    ∃ t, Runs a (tableLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 56 ∧ reg t 21 = (buffers a).offset ∧
      reg t 22 = ptr (buffers a) a.input.layout.base.table ∧
      reg t 0 = ptr (buffers a) a.input.layout.base.table ∧
      reg t 1 = (buffers a).state + 936 ∧
      reg t 9 = 352 := by
  have fit : 928 + 8 ≤ (buffers a).extent := Nat.le_trans (by decide) (Resources.room (p := buffers a) a.input).metadata
  have hdr : readLE (original a) 928 8 = a.input.layout.base.table :=
    by exact (show Input a.input.layout (buffers a).extent (original a) (request a) a.input.members from a.input.input).header.streamTable
  have p9 := c.atPC (off := 36) pc
  have read := c.read e fit
  rw [hdr] at read
  have access : s.mem.canRead (reg s 27+928) 8 = true := by
    rw [c.state]
    exact c.frame.read e _ _ (.inl (e.geometry.state fit (by decide)))
  let u10 := opf941d369 s
  have r9 := site9 e p9 access
  have p10 : At a u10 40 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p9.pc,BitVec.add_assoc]
    rfl
  let u11 := op8b090376 u10
  have r10 := site10 e p10
  have p11 : At a u11 44 := by
    refine ⟨?_,c.live,c.frame⟩
    change u10.pc + 4 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  let u12 := opaa1603e0 u11
  have r11 := site11 e p11
  have p12 : At a u12 48 := by
    refine ⟨?_,c.live,c.frame⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := op910ea361 u12
  have r12 := site12 e p12
  have p13 : At a u13 52 := by
    refine ⟨?_,c.live,c.frame⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := opd2802c09 u13
  have r13 := site13 e p13
  have p14 : At a u14 56 := by
    refine ⟨?_,c.live,c.frame⟩
    change u13.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  have path := ((((r9.append r10).append r11).append r12).append r13)

  have base : reg u14 22 = ptr (buffers a) a.input.layout.base.table := by
    change reg s 27 + s.mem.read64 (reg s 27+928) = _
    rw [c.state]
    exact congrArg ((buffers a).state + ·) read
  simp only [observe,c.state,List.cons_append,List.nil_append] at path
  exact ⟨u14,path,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,
    p14.pc,req,base,base,congrArg (· + 936) c.state,rfl⟩

end Quic.StreamNew.ARM64
