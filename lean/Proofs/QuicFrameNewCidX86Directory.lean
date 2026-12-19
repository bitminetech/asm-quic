import Proofs.QuicFrameNewCidSlot
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Validate

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)

abbrev entries (a : Invocation os) := directory a.b (original a)
abbrev newFloor (a : Invocation os) (h : Prefix) := max (entries a).floor h.prior

structure CheckLength (a : Invocation os) (h : Prefix) (d : Controls) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  conn : s.regs.rbx = slotBase a.b
  src : s.regs.rbp = relativeAddress a.b.packet (h.cursor+1)
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : s.regs.r13 = BitVec.ofNat 64 h.seq
  prior : s.regs.r9 = BitVec.ofNat 64 h.prior
  len : s.regs.rcx = BitVec.ofNat 64 h.size
  length : s.regs.rax = BitVec.ofNat 64 d.length

structure Retirement (a : Invocation os) (h : Prefix) (d : Controls) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  conn : s.regs.rbx = slotBase a.b
  src : s.regs.rbp = relativeAddress a.b.packet (h.cursor+1)
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : s.regs.r13 = BitVec.ofNat 64 h.seq
  prior : s.regs.r9 = BitVec.ofNat 64 h.prior
  len : s.regs.rcx = BitVec.ofNat 64 h.size
  queued : s.regs.rdx = BitVec.ofNat 64 d.queued
  floor : s.regs.rax = BitVec.ofNat 64 d.floor

structure Floored (a : Invocation os) (h : Prefix) (d : Controls) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  conn : s.regs.rbx = slotBase a.b
  src : s.regs.rbp = relativeAddress a.b.packet (h.cursor+1)
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : s.regs.r13 = BitVec.ofNat 64 h.seq
  prior : s.regs.r9 = BitVec.ofNat 64 (max d.floor h.prior)
  len : s.regs.rcx = BitVec.ofNat 64 h.size
  queued : s.regs.rdx = BitVec.ofNat 64 d.queued

structure Choices (a : Invocation os) (h : Prefix) (d : Controls) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  conn : s.regs.rbx = slotBase a.b
  src : s.regs.rbp = relativeAddress a.b.packet (h.cursor+1)
  output : s.regs.r12 = a.b.output
  next : s.regs.rsi = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : s.regs.r13 = BitVec.ofNat 64 h.seq
  prior : s.regs.r9 = BitVec.ofNat 64 (max d.floor h.prior)
  len : s.regs.rcx = BitVec.ofNat 64 h.size
  queued : s.regs.rdx = BitVec.ofNat 64 d.queued
  live : s.regs.r8 = BitVec.ofNat 64 d.inUse
  spare : s.regs.r11 = BitVec.ofNat 64 d.extra

def loadCheckLengthLog (p : Buffers) : List Event :=
  [⟨p.entry + 231, 4, [(.read, slotBase p + 104, 8)]⟩]

theorem loadCheckLength (e : Loaded load a) {h : Prefix}
    (q : Ready a h.seq h.prior h.cursor h.size s) (p62 : At a s 231) :
    ∃ t, Runs a (loadCheckLengthLog a.b) s t ∧ CheckLength a h (entries a) t ∧
      At a t 235 := by
  have c := q.base
  have cell62 : LimitCell a.b.arena (slotBase a.b + 104) := e.geometry.slot_cell 104 (by decide) (by decide)
  have read62 : wordAt (bytes s.mem) (slotBase a.b + 104) = BitVec.ofNat 64 (entries a).length := by
    have got := c.view.slot_read e.geometry 104 (by decide)
    rw [lengthWord] at got
    exact got
  have see62 : s.regs.rbx = slotBase a.b := q.conn
  let u63 := op488b4368 s
  have r62 := site62 e p62
  have p63 : At a u63 235 := by
    refine ⟨?_,p62.live,p62.frame⟩
    change s.rip + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  have val62 : s.mem.readSize .q (s.regs.rbx+104) = BitVec.ofNat 64 (entries a).length := by
    rw [see62]
    exact (read_word _ _ cell62.fit).trans read62
  have run := r62
  refine ⟨u63,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,val62⟩,p63⟩
  simpa [observe,loadCheckLengthLog,List.cons_append,List.nil_append,p62.pc,see62,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

def loadRetirementLog (p : Buffers) : List Event :=
  [⟨p.entry + 244, 7, [(.read, slotBase p + 224, 8)]⟩,
   ⟨p.entry + 251, 7, [(.read, slotBase p + 216, 8)]⟩]

theorem loadRetirement (e : Loaded load a) {h : Prefix}
    (q : CheckLength a h (entries a) s) (p65 : At a s 244) :
    ∃ t, Runs a (loadRetirementLog a.b) s t ∧ Retirement a h (entries a) t ∧
      At a t 258 := by
  have c := q.base
  have cell65 : LimitCell a.b.arena (slotBase a.b + 224) := e.geometry.slot_cell 224 (by decide) (by decide)
  have read65 : wordAt (bytes s.mem) (slotBase a.b + 224) = BitVec.ofNat 64 (entries a).queued := by
    have got := c.view.slot_read e.geometry 224 (by decide)
    rw [queuedWord] at got
    exact got
  have see65 : s.regs.rbx = slotBase a.b := q.conn
  let u66 := op488b93e0000000 s
  have r65 := site65 e p65
  have p66 : At a u66 251 := by
    refine ⟨?_,p65.live,p65.frame⟩
    change s.rip + 7 = _
    rw [p65.pc,BitVec.add_assoc]
    rfl
  have val65 : s.mem.readSize .q (s.regs.rbx+224) = BitVec.ofNat 64 (entries a).queued := by
    rw [see65]
    exact (read_word _ _ cell65.fit).trans read65
  have cell66 : LimitCell a.b.arena (slotBase a.b + 216) := e.geometry.slot_cell 216 (by decide) (by decide)
  have read66 : wordAt (bytes s.mem) (slotBase a.b + 216) = BitVec.ofNat 64 (entries a).floor := by
    have got := c.view.slot_read e.geometry 216 (by decide)
    rw [floorWord] at got
    exact got
  have see66 : u66.regs.rbx = slotBase a.b := q.conn
  let u67 := op488b83d8000000 u66
  have r66 := site66 e p66
  have p67 : At a u67 258 := by
    refine ⟨?_,p66.live,p66.frame⟩
    change u66.rip + 7 = _
    rw [p66.pc,BitVec.add_assoc]
    rfl
  have val66 : u66.mem.readSize .q (u66.regs.rbx+216) = BitVec.ofNat 64 (entries a).floor := by
    rw [see66]
    exact (read_word _ _ cell66.fit).trans read66
  have run := r65.append (r66)
  refine ⟨u67,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,val65,val66⟩,p67⟩
  simpa [observe,loadRetirementLog,List.cons_append,List.nil_append,p65.pc,p66.pc,see65,see66,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

def loadChoicesLog (p : Buffers) : List Event :=
  [⟨p.entry + 266, 7, [(.read, slotBase p + 136, 8)]⟩,
   ⟨p.entry + 273, 7, [(.read, slotBase p + 192, 8)]⟩]

theorem loadChoices (e : Loaded load a) {h : Prefix}
    (q : Floored a h (entries a) s) (p70 : At a s 266) :
    ∃ t, Runs a (loadChoicesLog a.b) s t ∧ Choices a h (entries a) t ∧
      At a t 280 := by
  have c := q.base
  have cell70 : LimitCell a.b.arena (slotBase a.b + 136) := e.geometry.slot_cell 136 (by decide) (by decide)
  have read70 : wordAt (bytes s.mem) (slotBase a.b + 136) = BitVec.ofNat 64 (entries a).inUse := by
    have got := c.view.slot_read e.geometry 136 (by decide)
    rw [liveWord] at got
    exact got
  have see70 : s.regs.rbx = slotBase a.b := q.conn
  let u71 := op4c8b8388000000 s
  have r70 := site70 e p70
  have p71 : At a u71 273 := by
    refine ⟨?_,p70.live,p70.frame⟩
    change s.rip + 7 = _
    rw [p70.pc,BitVec.add_assoc]
    rfl
  have val70 : s.mem.readSize .q (s.regs.rbx+136) = BitVec.ofNat 64 (entries a).inUse := by
    rw [see70]
    exact (read_word _ _ cell70.fit).trans read70
  have cell71 : LimitCell a.b.arena (slotBase a.b + 192) := e.geometry.slot_cell 192 (by decide) (by decide)
  have read71 : wordAt (bytes s.mem) (slotBase a.b + 192) = BitVec.ofNat 64 (entries a).extra := by
    have got := c.view.slot_read e.geometry 192 (by decide)
    rw [spareWord] at got
    exact got
  have see71 : u71.regs.rbx = slotBase a.b := q.conn
  let u72 := op4c8b9bc0000000 u71
  have r71 := site71 e p71
  have p72 : At a u72 280 := by
    refine ⟨?_,p71.live,p71.frame⟩
    change u71.rip + 7 = _
    rw [p71.pc,BitVec.add_assoc]
    rfl
  have val71 : u71.mem.readSize .q (u71.regs.rbx+192) = BitVec.ofNat 64 (entries a).extra := by
    rw [see71]
    exact (read_word _ _ cell71.fit).trans read71
  have run := r70.append (r71)
  refine ⟨u72,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,val70,val71⟩,p72⟩
  simpa [observe,loadChoicesLog,List.cons_append,List.nil_append,p70.pc,p71.pc,see70,see71,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

end Quic.FrameNewCid.X86_64
