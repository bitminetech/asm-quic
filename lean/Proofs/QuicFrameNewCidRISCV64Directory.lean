import Proofs.QuicFrameNewCidSlot
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Validate

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

abbrev entries (a : Invocation) := directory a.b (original a)
abbrev newFloor (a : Invocation) (h : Prefix) := max (entries a).floor h.prior

structure CheckLength (a : Invocation) (h : Prefix) (d : Controls) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  conn : HasWord s 9 (slotBase a.b)
  src : HasWord s 18 (relativeAddress a.b.packet (h.cursor+1))
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 (h.cursor+1+h.size+16))
  seq : HasWord s 20 (BitVec.ofNat 64 h.seq)
  prior : HasWord s 15 (BitVec.ofNat 64 h.prior)
  len : HasWord s 13 (BitVec.ofNat 64 h.size)
  length : HasWord s 17 (BitVec.ofNat 64 d.length)
  init : Initialized s

structure Retirement (a : Invocation) (h : Prefix) (d : Controls) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  conn : HasWord s 9 (slotBase a.b)
  src : HasWord s 18 (relativeAddress a.b.packet (h.cursor+1))
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 (h.cursor+1+h.size+16))
  seq : HasWord s 20 (BitVec.ofNat 64 h.seq)
  prior : HasWord s 15 (BitVec.ofNat 64 h.prior)
  len : HasWord s 13 (BitVec.ofNat 64 h.size)
  queued : HasWord s 12 (BitVec.ofNat 64 d.queued)
  floor : HasWord s 17 (BitVec.ofNat 64 d.floor)
  init : Initialized s

structure Floored (a : Invocation) (h : Prefix) (d : Controls) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  conn : HasWord s 9 (slotBase a.b)
  src : HasWord s 18 (relativeAddress a.b.packet (h.cursor+1))
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 (h.cursor+1+h.size+16))
  seq : HasWord s 20 (BitVec.ofNat 64 h.seq)
  prior : HasWord s 15 (BitVec.ofNat 64 (max d.floor h.prior))
  len : HasWord s 13 (BitVec.ofNat 64 h.size)
  queued : HasWord s 12 (BitVec.ofNat 64 d.queued)
  init : Initialized s

structure Choices (a : Invocation) (h : Prefix) (d : Controls) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  conn : HasWord s 9 (slotBase a.b)
  src : HasWord s 18 (relativeAddress a.b.packet (h.cursor+1))
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 (h.cursor+1+h.size+16))
  seq : HasWord s 20 (BitVec.ofNat 64 h.seq)
  prior : HasWord s 15 (BitVec.ofNat 64 (max d.floor h.prior))
  len : HasWord s 13 (BitVec.ofNat 64 h.size)
  queued : HasWord s 12 (BitVec.ofNat 64 d.queued)
  live : HasWord s 14 (BitVec.ofNat 64 d.inUse)
  spare : HasWord s 16 (BitVec.ofNat 64 d.extra)
  init : Initialized s

def loadCheckLengthLog (p : Buffers) : List Event :=
  [⟨p.entry + 170, 4, [(.read, slotBase p + 104, 8)]⟩]

theorem loadCheckLength (e : Loaded load a) {h : Prefix}
    (q : Ready a h.seq h.prior h.cursor h.size s) (p60 : At (a := a) load s 170) :
    ∃ t, Runs a (loadCheckLengthLog a.b) s t ∧ CheckLength a h (entries a) t ∧
      At (a := a) load t 174 := by
  have c := q.base
  have cell60 : LimitCell a.b.arena (slotBase a.b + 104) := e.geometry.slot_cell 104 (by decide) (by decide)
  have read60 : wordAt (bytes a s) (slotBase a.b + 104) = BitVec.ofNat 64 (entries a).length := by
    have got := c.view.slot_read e.geometry 104 (by decide)
    rw [lengthWord] at got
    exact got
  have val60 : mappedBytes (mapping a s) (slotBase a.b + 104) 8 = BitVec.ofNat 64 (entries a).length :=
    (mappedWord (m := bytes a s) cell60.fit rfl).trans read60
  have ptr60 : HasWord s 9 (slotBase a.b) := q.conn
  obtain ⟨r60,p61⟩ := one_load8 e p60 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr60 104 rfl (slotBase a.b + 104) rfl
    ⟨by decide,cell60.align,.inr (.inr (.inl cell60.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val60] at r60 p61
  have see60 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := ptr60
    simp [reg,val]
  let u61 := regStep load.actualEntry 170 s 17 (BitVec.ofNat 64 (entries a).length)
  change At (a := a) load u61 174 at p61
  have w60 : HasWord u61 17 (BitVec.ofNat 64 (entries a).length) := word_set (validReg _ (by decide)) _
  have run := r60
  refine ⟨u61,?_,⟨⟨c.frame.mem p61.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩,q.conn.regKeep (by decide),q.src.regKeep (by decide),q.output.regKeep (by decide),q.next.regKeep (by decide),q.seq.regKeep (by decide),q.prior.regKeep (by decide),q.len.regKeep (by decide),w60,q.init.write⟩,p61⟩
  simpa only [observe,loadCheckLengthLog,List.cons_append,List.nil_append,e.entry,e.width,see60] using run

def loadRetirementLog (p : Buffers) : List Event :=
  [⟨p.entry + 178, 2, [(.read, slotBase p + 224, 8)]⟩,
   ⟨p.entry + 180, 4, [(.read, slotBase p + 216, 8)]⟩]

theorem loadRetirement (e : Loaded load a) {h : Prefix}
    (q : CheckLength a h (entries a) s) (p62 : At (a := a) load s 178) :
    ∃ t, Runs a (loadRetirementLog a.b) s t ∧ Retirement a h (entries a) t ∧
      At (a := a) load t 184 := by
  have c := q.base
  have cell62 : LimitCell a.b.arena (slotBase a.b + 224) := e.geometry.slot_cell 224 (by decide) (by decide)
  have read62 : wordAt (bytes a s) (slotBase a.b + 224) = BitVec.ofNat 64 (entries a).queued := by
    have got := c.view.slot_read e.geometry 224 (by decide)
    rw [queuedWord] at got
    exact got
  have val62 : mappedBytes (mapping a s) (slotBase a.b + 224) 8 = BitVec.ofNat 64 (entries a).queued :=
    (mappedWord (m := bytes a s) cell62.fit rfl).trans read62
  have ptr62 : HasWord s 9 (slotBase a.b) := q.conn
  obtain ⟨r62,p63⟩ := one_load8 e p62 (by decide) (src := 9) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr62 224 rfl (slotBase a.b + 224) rfl
    ⟨by decide,cell62.align,.inr (.inr (.inl cell62.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val62] at r62 p63
  have see62 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := ptr62
    simp [reg,val]
  let u63 := regStep load.actualEntry 178 s 12 (BitVec.ofNat 64 (entries a).queued)
  change At (a := a) load u63 180 at p63
  have w62 : HasWord u63 12 (BitVec.ofNat 64 (entries a).queued) := word_set (validReg _ (by decide)) _
  have cell63 : LimitCell a.b.arena (slotBase a.b + 216) := e.geometry.slot_cell 216 (by decide) (by decide)
  have read63 : wordAt (bytes a s) (slotBase a.b + 216) = BitVec.ofNat 64 (entries a).floor := by
    have got := c.view.slot_read e.geometry 216 (by decide)
    rw [floorWord] at got
    exact got
  have val63 : mappedBytes (mapping a u63) (slotBase a.b + 216) 8 = BitVec.ofNat 64 (entries a).floor :=
    (mappedWord (m := bytes a s) cell63.fit rfl).trans read63
  have ptr63 : HasWord u63 9 (slotBase a.b) := q.conn.regKeep (by decide)
  obtain ⟨r63,p64⟩ := one_load8 e p63 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr63 216 rfl (slotBase a.b + 216) rfl
    ⟨by decide,cell63.align,.inr (.inr (.inl cell63.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val63] at r63 p64
  have see63 : reg u63 .x9 = slotBase a.b := by
    have val : u63.regs.get? .x9 = some (slotBase a.b) := ptr63
    simp [reg,val]
  let u64 := regStep load.actualEntry 180 u63 17 (BitVec.ofNat 64 (entries a).floor)
  change At (a := a) load u64 184 at p64
  have w63 : HasWord u64 17 (BitVec.ofNat 64 (entries a).floor) := word_set (validReg _ (by decide)) _
  have run := r62.append (r63)
  refine ⟨u64,?_,⟨⟨c.frame.mem p64.frame rfl,c.view,c.spill,((c.sp.regKeep (by decide)).regKeep (by decide))⟩,(q.conn.regKeep (by decide)).regKeep (by decide),(q.src.regKeep (by decide)).regKeep (by decide),(q.output.regKeep (by decide)).regKeep (by decide),(q.next.regKeep (by decide)).regKeep (by decide),(q.seq.regKeep (by decide)).regKeep (by decide),(q.prior.regKeep (by decide)).regKeep (by decide),(q.len.regKeep (by decide)).regKeep (by decide),w62.regKeep (by decide),w63,q.init.write.write⟩,p64⟩
  simpa only [observe,loadRetirementLog,List.cons_append,List.nil_append,e.entry,e.width,see62,see63] using run

def loadChoicesLog (p : Buffers) : List Event :=
  [⟨p.entry + 190, 2, [(.read, slotBase p + 136, 8)]⟩,
   ⟨p.entry + 192, 4, [(.read, slotBase p + 192, 8)]⟩]

theorem loadChoices (e : Loaded load a) {h : Prefix}
    (q : Floored a h (entries a) s) (p66 : At (a := a) load s 190) :
    ∃ t, Runs a (loadChoicesLog a.b) s t ∧ Choices a h (entries a) t ∧
      At (a := a) load t 196 := by
  have c := q.base
  have cell66 : LimitCell a.b.arena (slotBase a.b + 136) := e.geometry.slot_cell 136 (by decide) (by decide)
  have read66 : wordAt (bytes a s) (slotBase a.b + 136) = BitVec.ofNat 64 (entries a).inUse := by
    have got := c.view.slot_read e.geometry 136 (by decide)
    rw [liveWord] at got
    exact got
  have val66 : mappedBytes (mapping a s) (slotBase a.b + 136) 8 = BitVec.ofNat 64 (entries a).inUse :=
    (mappedWord (m := bytes a s) cell66.fit rfl).trans read66
  have ptr66 : HasWord s 9 (slotBase a.b) := q.conn
  obtain ⟨r66,p67⟩ := one_load8 e p66 (by decide) (src := 9) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr66 136 rfl (slotBase a.b + 136) rfl
    ⟨by decide,cell66.align,.inr (.inr (.inl cell66.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val66] at r66 p67
  have see66 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := ptr66
    simp [reg,val]
  let u67 := regStep load.actualEntry 190 s 14 (BitVec.ofNat 64 (entries a).inUse)
  change At (a := a) load u67 192 at p67
  have w66 : HasWord u67 14 (BitVec.ofNat 64 (entries a).inUse) := word_set (validReg _ (by decide)) _
  have cell67 : LimitCell a.b.arena (slotBase a.b + 192) := e.geometry.slot_cell 192 (by decide) (by decide)
  have read67 : wordAt (bytes a s) (slotBase a.b + 192) = BitVec.ofNat 64 (entries a).extra := by
    have got := c.view.slot_read e.geometry 192 (by decide)
    rw [spareWord] at got
    exact got
  have val67 : mappedBytes (mapping a u67) (slotBase a.b + 192) 8 = BitVec.ofNat 64 (entries a).extra :=
    (mappedWord (m := bytes a s) cell67.fit rfl).trans read67
  have ptr67 : HasWord u67 9 (slotBase a.b) := q.conn.regKeep (by decide)
  obtain ⟨r67,p68⟩ := one_load8 e p67 (by decide) (src := 9) (dst := 16)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr67 192 rfl (slotBase a.b + 192) rfl
    ⟨by decide,cell67.align,.inr (.inr (.inl cell67.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val67] at r67 p68
  have see67 : reg u67 .x9 = slotBase a.b := by
    have val : u67.regs.get? .x9 = some (slotBase a.b) := ptr67
    simp [reg,val]
  let u68 := regStep load.actualEntry 192 u67 16 (BitVec.ofNat 64 (entries a).extra)
  change At (a := a) load u68 196 at p68
  have w67 : HasWord u68 16 (BitVec.ofNat 64 (entries a).extra) := word_set (validReg _ (by decide)) _
  have run := r66.append (r67)
  refine ⟨u68,?_,⟨⟨c.frame.mem p68.frame rfl,c.view,c.spill,((c.sp.regKeep (by decide)).regKeep (by decide))⟩,(q.conn.regKeep (by decide)).regKeep (by decide),(q.src.regKeep (by decide)).regKeep (by decide),(q.output.regKeep (by decide)).regKeep (by decide),(q.next.regKeep (by decide)).regKeep (by decide),(q.seq.regKeep (by decide)).regKeep (by decide),(q.prior.regKeep (by decide)).regKeep (by decide),(q.len.regKeep (by decide)).regKeep (by decide),(q.queued.regKeep (by decide)).regKeep (by decide),w66.regKeep (by decide),w67,q.init.write.write⟩,p68⟩
  simpa only [observe,loadChoicesLog,List.cons_append,List.nil_append,e.entry,e.width,see66,see67] using run

end Quic.FrameNewCid.RISCV64
