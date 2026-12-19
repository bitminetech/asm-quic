import Proofs.QuicFrameNewCidSlot
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Validate

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

abbrev entries (a : Invocation os) := directory a.b (original a)
abbrev newFloor (a : Invocation os) (h : Prefix) := max (entries a).floor h.prior

structure CheckLength (a : Invocation os) (h : Prefix) (d : Controls) (s : State) : Prop where
  base : Epilogue a (original a) s
  conn : reg s 19 = slotBase a.b
  src : reg s 20 = relativeAddress a.b.packet (h.cursor+1)
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : reg s 22 = BitVec.ofNat 64 h.seq
  prior : reg s 6 = BitVec.ofNat 64 h.prior
  len : reg s 3 = BitVec.ofNat 64 h.size
  length : reg s 7 = BitVec.ofNat 64 d.length

structure Retirement (a : Invocation os) (h : Prefix) (d : Controls) (s : State) : Prop where
  base : Epilogue a (original a) s
  conn : reg s 19 = slotBase a.b
  src : reg s 20 = relativeAddress a.b.packet (h.cursor+1)
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : reg s 22 = BitVec.ofNat 64 h.seq
  prior : reg s 6 = BitVec.ofNat 64 h.prior
  len : reg s 3 = BitVec.ofNat 64 h.size
  queued : reg s 2 = BitVec.ofNat 64 d.queued
  floor : reg s 7 = BitVec.ofNat 64 d.floor

structure Floored (a : Invocation os) (h : Prefix) (d : Controls) (s : State) : Prop where
  base : Epilogue a (original a) s
  conn : reg s 19 = slotBase a.b
  src : reg s 20 = relativeAddress a.b.packet (h.cursor+1)
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : reg s 22 = BitVec.ofNat 64 h.seq
  prior : reg s 6 = BitVec.ofNat 64 (max d.floor h.prior)
  len : reg s 3 = BitVec.ofNat 64 h.size
  queued : reg s 2 = BitVec.ofNat 64 d.queued

structure Choices (a : Invocation os) (h : Prefix) (d : Controls) (s : State) : Prop where
  base : Epilogue a (original a) s
  conn : reg s 19 = slotBase a.b
  src : reg s 20 = relativeAddress a.b.packet (h.cursor+1)
  output : reg s 21 = a.b.output
  next : reg s 1 = BitVec.ofNat 64 (h.cursor+1+h.size+16)
  seq : reg s 22 = BitVec.ofNat 64 h.seq
  prior : reg s 6 = BitVec.ofNat 64 (max d.floor h.prior)
  len : reg s 3 = BitVec.ofNat 64 h.size
  queued : reg s 2 = BitVec.ofNat 64 d.queued
  live : reg s 4 = BitVec.ofNat 64 d.inUse
  spare : reg s 5 = BitVec.ofNat 64 d.extra

def loadCheckLengthLog (p : Buffers) : List Event :=
  [⟨p.entry + 224, 4, [(.read, slotBase p + 104, 8)]⟩]

theorem loadCheckLength (e : Loaded load a) {h : Prefix}
    (q : Ready a h.seq h.prior h.cursor h.size s) (p56 : At a s 224) :
    ∃ t, Runs a (loadCheckLengthLog a.b) s t ∧ CheckLength a h (entries a) t ∧
      At a t 228 := by
  have c := q.base
  have cell56 : LimitCell a.b.arena (slotBase a.b + 104) := e.geometry.slot_cell 104 (by decide) (by decide)
  have read56 : wordAt (bytes s.mem) (slotBase a.b + 104) = BitVec.ofNat 64 (entries a).length := by
    have got := c.view.slot_read e.geometry 104 (by decide)
    rw [lengthWord] at got
    exact got
  have see56 : reg s 19 = slotBase a.b := q.conn
  have permit56 : s.mem.canRead (reg s 19+104) 8 = true := by
    rw [see56]
    exact MemoryFrame.readable p56.frame _ _ (e.arenaRead _ _ cell56.hit)
  let u57 := opf9403667 s
  have r56 := site56 e p56 permit56
  have p57 : At a u57 228 := by
    refine ⟨?_,p56.live,p56.frame⟩
    change s.pc + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have val56 : s.mem.read64 (reg s 19+104) = BitVec.ofNat 64 (entries a).length := by
    rw [see56]
    exact (read_word _ _ cell56.fit).trans read56
  have run := r56
  refine ⟨u57,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,val56⟩,p57⟩
  simpa only [observe,loadCheckLengthLog,List.cons_append,List.nil_append,see56] using run

def loadRetirementLog (p : Buffers) : List Event :=
  [⟨p.entry + 232, 4, [(.read, slotBase p + 224, 8)]⟩,
   ⟨p.entry + 236, 4, [(.read, slotBase p + 216, 8)]⟩]

theorem loadRetirement (e : Loaded load a) {h : Prefix}
    (q : CheckLength a h (entries a) s) (p58 : At a s 232) :
    ∃ t, Runs a (loadRetirementLog a.b) s t ∧ Retirement a h (entries a) t ∧
      At a t 240 := by
  have c := q.base
  have cell58 : LimitCell a.b.arena (slotBase a.b + 224) := e.geometry.slot_cell 224 (by decide) (by decide)
  have read58 : wordAt (bytes s.mem) (slotBase a.b + 224) = BitVec.ofNat 64 (entries a).queued := by
    have got := c.view.slot_read e.geometry 224 (by decide)
    rw [queuedWord] at got
    exact got
  have see58 : reg s 19 = slotBase a.b := q.conn
  have permit58 : s.mem.canRead (reg s 19+224) 8 = true := by
    rw [see58]
    exact MemoryFrame.readable p58.frame _ _ (e.arenaRead _ _ cell58.hit)
  let u59 := opf9407262 s
  have r58 := site58 e p58 permit58
  have p59 : At a u59 236 := by
    refine ⟨?_,p58.live,p58.frame⟩
    change s.pc + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  have val58 : s.mem.read64 (reg s 19+224) = BitVec.ofNat 64 (entries a).queued := by
    rw [see58]
    exact (read_word _ _ cell58.fit).trans read58
  have cell59 : LimitCell a.b.arena (slotBase a.b + 216) := e.geometry.slot_cell 216 (by decide) (by decide)
  have read59 : wordAt (bytes s.mem) (slotBase a.b + 216) = BitVec.ofNat 64 (entries a).floor := by
    have got := c.view.slot_read e.geometry 216 (by decide)
    rw [floorWord] at got
    exact got
  have see59 : reg u59 19 = slotBase a.b := q.conn
  have permit59 : u59.mem.canRead (reg u59 19+216) 8 = true := by
    rw [see59]
    exact MemoryFrame.readable p59.frame _ _ (e.arenaRead _ _ cell59.hit)
  let u60 := opf9406e67 u59
  have r59 := site59 e p59 permit59
  have p60 : At a u60 240 := by
    refine ⟨?_,p59.live,p59.frame⟩
    change u59.pc + 4 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  have val59 : u59.mem.read64 (reg u59 19+216) = BitVec.ofNat 64 (entries a).floor := by
    rw [see59]
    exact (read_word _ _ cell59.fit).trans read59
  have run := r58.append (r59)
  refine ⟨u60,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,val58,val59⟩,p60⟩
  simpa only [observe,loadRetirementLog,List.cons_append,List.nil_append,see58,see59] using run

def loadChoicesLog (p : Buffers) : List Event :=
  [⟨p.entry + 252, 4, [(.read, slotBase p + 136, 8)]⟩,
   ⟨p.entry + 256, 4, [(.read, slotBase p + 192, 8)]⟩]

theorem loadChoices (e : Loaded load a) {h : Prefix}
    (q : Floored a h (entries a) s) (p63 : At a s 252) :
    ∃ t, Runs a (loadChoicesLog a.b) s t ∧ Choices a h (entries a) t ∧
      At a t 260 := by
  have c := q.base
  have cell63 : LimitCell a.b.arena (slotBase a.b + 136) := e.geometry.slot_cell 136 (by decide) (by decide)
  have read63 : wordAt (bytes s.mem) (slotBase a.b + 136) = BitVec.ofNat 64 (entries a).inUse := by
    have got := c.view.slot_read e.geometry 136 (by decide)
    rw [liveWord] at got
    exact got
  have see63 : reg s 19 = slotBase a.b := q.conn
  have permit63 : s.mem.canRead (reg s 19+136) 8 = true := by
    rw [see63]
    exact MemoryFrame.readable p63.frame _ _ (e.arenaRead _ _ cell63.hit)
  let u64 := opf9404664 s
  have r63 := site63 e p63 permit63
  have p64 : At a u64 256 := by
    refine ⟨?_,p63.live,p63.frame⟩
    change s.pc + 4 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  have val63 : s.mem.read64 (reg s 19+136) = BitVec.ofNat 64 (entries a).inUse := by
    rw [see63]
    exact (read_word _ _ cell63.fit).trans read63
  have cell64 : LimitCell a.b.arena (slotBase a.b + 192) := e.geometry.slot_cell 192 (by decide) (by decide)
  have read64 : wordAt (bytes s.mem) (slotBase a.b + 192) = BitVec.ofNat 64 (entries a).extra := by
    have got := c.view.slot_read e.geometry 192 (by decide)
    rw [spareWord] at got
    exact got
  have see64 : reg u64 19 = slotBase a.b := q.conn
  have permit64 : u64.mem.canRead (reg u64 19+192) 8 = true := by
    rw [see64]
    exact MemoryFrame.readable p64.frame _ _ (e.arenaRead _ _ cell64.hit)
  let u65 := opf9406265 u64
  have r64 := site64 e p64 permit64
  have p65 : At a u65 260 := by
    refine ⟨?_,p64.live,p64.frame⟩
    change u64.pc + 4 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  have val64 : u64.mem.read64 (reg u64 19+192) = BitVec.ofNat 64 (entries a).extra := by
    rw [see64]
    exact (read_word _ _ cell64.fit).trans read64
  have run := r63.append (r64)
  refine ⟨u65,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,val63,val64⟩,p65⟩
  simpa only [observe,loadChoicesLog,List.cons_append,List.nil_append,see63,see64] using run

end Quic.FrameNewCid.ARM64
