import Proofs.QuicFrameNewCidPromotion
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Destination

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

def promote0Log (p : Buffers) : List Event :=
  [⟨p.entry + 258, 4, [(.read, slotBase p + 160, 8)]⟩,
   ⟨p.entry + 262, 4, [(.write, slotBase p + 104, 8)]⟩]

theorem promote0 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p87 : At (a := a) load s 258) :
    ∃ t, Runs a (promote0Log a.b) s t ∧ Destination a h d id (moveWord a.b m 0) 104 t ∧
      At (a := a) load t 266 := by
  have c := q.plan.base
  have src87 : HasWord s 9 (slotBase a.b) := q.plan.conn
  have show87 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := src87
    simp [reg,val]
  have input87_0 : LimitCell a.b.arena (slotBase a.b + 160) := e.geometry.slot_cell 160 (by decide) (by decide)
  have word87_0 : wordAt (bytes a s) (slotBase a.b + 160) = BitVec.ofNat 64 (slotWord a.b m 160) := by
    have eq := c.view.slot_read e.geometry 160 (by decide)
    exact eq
  have val87 : mappedBytes (mapping a s) (slotBase a.b + 160) 8 = BitVec.ofNat 64 (slotWord a.b m 160) :=
    (mappedWord (m := bytes a s) input87_0.fit rfl).trans word87_0
  obtain ⟨r87,p88⟩ := one_load8 e p87 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src87 160 rfl (slotBase a.b + 160) rfl
    ⟨by decide,input87_0.align,.inr (.inr (.inl input87_0.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val87] at r87 p88
  let u88 := regStep load.actualEntry 258 s 17 (BitVec.ofNat 64 (slotWord a.b m 160))
  change At (a := a) load u88 262 at p88
  have w87 : HasWord u88 17 (BitVec.ofNat 64 (slotWord a.b m 160)) := word_set (validReg _ (by decide)) _
  have c88 : Epilogue a (m) u88 := ⟨c.frame.mem p88.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have b88 : HasWord u88 10 (slotBase a.b + 104) := q.dst.regKeep (by decide)
  have see88 : reg u88 .x10 = slotBase a.b + 104 := by
    have val : u88.regs.get? .x10 = some (slotBase a.b + 104) := b88
    simp [reg,val]
  have cell88_0 : LimitCell a.b.arena (slotBase a.b + 104) := by
    exact e.geometry.slot_cell 104 (by decide) (by decide)
  have ok88 : canWrite a.b (slotBase a.b + 104) 8 := ⟨by decide,cell88_0.align,.inr (.inl cell88_0.hit)⟩
  have val88 : HasWord u88 17 (BitVec.ofNat 64 (slotWord a.b m 160)) := w87
  let u89 := storeStep load.actualEntry 262 u88 (a.physical (slotBase a.b + 104)) 8 ((BitVec.ofNat 64 (slotWord a.b m 160)).setWidth 64)
  obtain ⟨r88,p89⟩ := one_store8 e p88 (by decide) (base := 10) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 104) b88 val88 0 rfl (by rw [BitVec.add_assoc]; rfl) ok88 cell88_0.align
  change At (a := a) load u89 266 at p89
  have c89 : Epilogue a (written (m) (slotBase a.b + 104) (BitVec.ofNat 64 (slotWord a.b m 160))) u89 :=
    c88.store e (.inl cell88_0.hit) cell88_0.align (off := 262) _ p89.frame
  have run := r87.append (r88)
  refine ⟨u89,?_,⟨⟨c89,((q.plan.conn).regKeep (by decide)).storeKeep,((q.plan.src).regKeep (by decide)).storeKeep,((q.plan.output).regKeep (by decide)).storeKeep,((q.plan.next).regKeep (by decide)).storeKeep,((q.plan.seq).regKeep (by decide)).storeKeep,((q.plan.prior).regKeep (by decide)).storeKeep,((q.plan.len).regKeep (by decide)).storeKeep,((q.plan.queued).regKeep (by decide)).storeKeep,((q.plan.live).regKeep (by decide)).storeKeep,((q.plan.spare).regKeep (by decide)).storeKeep,q.plan.init.write.store⟩,((q.dst).regKeep (by decide)).storeKeep⟩,p89⟩
  simpa only [observe,promote0Log,List.cons_append,List.nil_append,e.entry,e.width,show87,see88,BitVec.add_assoc] using run

def promote8Log (p : Buffers) : List Event :=
  [⟨p.entry + 266, 4, [(.read, slotBase p + 168, 8)]⟩,
   ⟨p.entry + 270, 4, [(.write, slotBase p + 112, 8)]⟩]

theorem promote8 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p89 : At (a := a) load s 266) :
    ∃ t, Runs a (promote8Log a.b) s t ∧ Destination a h d id (moveWord a.b m 8) 104 t ∧
      At (a := a) load t 274 := by
  have c := q.plan.base
  have src89 : HasWord s 9 (slotBase a.b) := q.plan.conn
  have show89 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := src89
    simp [reg,val]
  have input89_0 : LimitCell a.b.arena (slotBase a.b + 168) := e.geometry.slot_cell 168 (by decide) (by decide)
  have word89_0 : wordAt (bytes a s) (slotBase a.b + 168) = BitVec.ofNat 64 (slotWord a.b m 168) := by
    have eq := c.view.slot_read e.geometry 168 (by decide)
    exact eq
  have val89 : mappedBytes (mapping a s) (slotBase a.b + 168) 8 = BitVec.ofNat 64 (slotWord a.b m 168) :=
    (mappedWord (m := bytes a s) input89_0.fit rfl).trans word89_0
  obtain ⟨r89,p90⟩ := one_load8 e p89 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src89 168 rfl (slotBase a.b + 168) rfl
    ⟨by decide,input89_0.align,.inr (.inr (.inl input89_0.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val89] at r89 p90
  let u90 := regStep load.actualEntry 266 s 17 (BitVec.ofNat 64 (slotWord a.b m 168))
  change At (a := a) load u90 270 at p90
  have w89 : HasWord u90 17 (BitVec.ofNat 64 (slotWord a.b m 168)) := word_set (validReg _ (by decide)) _
  have c90 : Epilogue a (m) u90 := ⟨c.frame.mem p90.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have b90 : HasWord u90 10 (slotBase a.b + 104) := q.dst.regKeep (by decide)
  have see90 : reg u90 .x10 = slotBase a.b + 104 := by
    have val : u90.regs.get? .x10 = some (slotBase a.b + 104) := b90
    simp [reg,val]
  have cell90_0 : LimitCell a.b.arena (slotBase a.b + 112) := by
    exact e.geometry.slot_cell 112 (by decide) (by decide)
  have ok90 : canWrite a.b (slotBase a.b + 112) 8 := ⟨by decide,cell90_0.align,.inr (.inl cell90_0.hit)⟩
  have val90 : HasWord u90 17 (BitVec.ofNat 64 (slotWord a.b m 168)) := w89
  let u91 := storeStep load.actualEntry 270 u90 (a.physical (slotBase a.b + 112)) 8 ((BitVec.ofNat 64 (slotWord a.b m 168)).setWidth 64)
  obtain ⟨r90,p91⟩ := one_store8 e p90 (by decide) (base := 10) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 112) b90 val90 8 rfl (by rw [BitVec.add_assoc]; rfl) ok90 cell90_0.align
  change At (a := a) load u91 274 at p91
  have c91 : Epilogue a (written (m) (slotBase a.b + 112) (BitVec.ofNat 64 (slotWord a.b m 168))) u91 :=
    c90.store e (.inl cell90_0.hit) cell90_0.align (off := 270) _ p91.frame
  have run := r89.append (r90)
  refine ⟨u91,?_,⟨⟨c91,((q.plan.conn).regKeep (by decide)).storeKeep,((q.plan.src).regKeep (by decide)).storeKeep,((q.plan.output).regKeep (by decide)).storeKeep,((q.plan.next).regKeep (by decide)).storeKeep,((q.plan.seq).regKeep (by decide)).storeKeep,((q.plan.prior).regKeep (by decide)).storeKeep,((q.plan.len).regKeep (by decide)).storeKeep,((q.plan.queued).regKeep (by decide)).storeKeep,((q.plan.live).regKeep (by decide)).storeKeep,((q.plan.spare).regKeep (by decide)).storeKeep,q.plan.init.write.store⟩,((q.dst).regKeep (by decide)).storeKeep⟩,p91⟩
  simpa only [observe,promote8Log,List.cons_append,List.nil_append,e.entry,e.width,show89,see90,BitVec.add_assoc] using run

def promote16Log (p : Buffers) : List Event :=
  [⟨p.entry + 274, 4, [(.read, slotBase p + 176, 8)]⟩,
   ⟨p.entry + 278, 4, [(.write, slotBase p + 120, 8)]⟩]

theorem promote16 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p91 : At (a := a) load s 274) :
    ∃ t, Runs a (promote16Log a.b) s t ∧ Destination a h d id (moveWord a.b m 16) 104 t ∧
      At (a := a) load t 282 := by
  have c := q.plan.base
  have src91 : HasWord s 9 (slotBase a.b) := q.plan.conn
  have show91 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := src91
    simp [reg,val]
  have input91_0 : LimitCell a.b.arena (slotBase a.b + 176) := e.geometry.slot_cell 176 (by decide) (by decide)
  have word91_0 : wordAt (bytes a s) (slotBase a.b + 176) = BitVec.ofNat 64 (slotWord a.b m 176) := by
    have eq := c.view.slot_read e.geometry 176 (by decide)
    exact eq
  have val91 : mappedBytes (mapping a s) (slotBase a.b + 176) 8 = BitVec.ofNat 64 (slotWord a.b m 176) :=
    (mappedWord (m := bytes a s) input91_0.fit rfl).trans word91_0
  obtain ⟨r91,p92⟩ := one_load8 e p91 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src91 176 rfl (slotBase a.b + 176) rfl
    ⟨by decide,input91_0.align,.inr (.inr (.inl input91_0.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val91] at r91 p92
  let u92 := regStep load.actualEntry 274 s 17 (BitVec.ofNat 64 (slotWord a.b m 176))
  change At (a := a) load u92 278 at p92
  have w91 : HasWord u92 17 (BitVec.ofNat 64 (slotWord a.b m 176)) := word_set (validReg _ (by decide)) _
  have c92 : Epilogue a (m) u92 := ⟨c.frame.mem p92.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have b92 : HasWord u92 10 (slotBase a.b + 104) := q.dst.regKeep (by decide)
  have see92 : reg u92 .x10 = slotBase a.b + 104 := by
    have val : u92.regs.get? .x10 = some (slotBase a.b + 104) := b92
    simp [reg,val]
  have cell92_0 : LimitCell a.b.arena (slotBase a.b + 120) := by
    exact e.geometry.slot_cell 120 (by decide) (by decide)
  have ok92 : canWrite a.b (slotBase a.b + 120) 8 := ⟨by decide,cell92_0.align,.inr (.inl cell92_0.hit)⟩
  have val92 : HasWord u92 17 (BitVec.ofNat 64 (slotWord a.b m 176)) := w91
  let u93 := storeStep load.actualEntry 278 u92 (a.physical (slotBase a.b + 120)) 8 ((BitVec.ofNat 64 (slotWord a.b m 176)).setWidth 64)
  obtain ⟨r92,p93⟩ := one_store8 e p92 (by decide) (base := 10) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 120) b92 val92 16 rfl (by rw [BitVec.add_assoc]; rfl) ok92 cell92_0.align
  change At (a := a) load u93 282 at p93
  have c93 : Epilogue a (written (m) (slotBase a.b + 120) (BitVec.ofNat 64 (slotWord a.b m 176))) u93 :=
    c92.store e (.inl cell92_0.hit) cell92_0.align (off := 278) _ p93.frame
  have run := r91.append (r92)
  refine ⟨u93,?_,⟨⟨c93,((q.plan.conn).regKeep (by decide)).storeKeep,((q.plan.src).regKeep (by decide)).storeKeep,((q.plan.output).regKeep (by decide)).storeKeep,((q.plan.next).regKeep (by decide)).storeKeep,((q.plan.seq).regKeep (by decide)).storeKeep,((q.plan.prior).regKeep (by decide)).storeKeep,((q.plan.len).regKeep (by decide)).storeKeep,((q.plan.queued).regKeep (by decide)).storeKeep,((q.plan.live).regKeep (by decide)).storeKeep,((q.plan.spare).regKeep (by decide)).storeKeep,q.plan.init.write.store⟩,((q.dst).regKeep (by decide)).storeKeep⟩,p93⟩
  simpa only [observe,promote16Log,List.cons_append,List.nil_append,e.entry,e.width,show91,see92,BitVec.add_assoc] using run

def promote24Log (p : Buffers) : List Event :=
  [⟨p.entry + 282, 4, [(.read, slotBase p + 184, 8)]⟩,
   ⟨p.entry + 286, 4, [(.write, slotBase p + 128, 8)]⟩]

theorem promote24 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p93 : At (a := a) load s 282) :
    ∃ t, Runs a (promote24Log a.b) s t ∧ Destination a h d id (moveWord a.b m 24) 104 t ∧
      At (a := a) load t 290 := by
  have c := q.plan.base
  have src93 : HasWord s 9 (slotBase a.b) := q.plan.conn
  have show93 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := src93
    simp [reg,val]
  have input93_0 : LimitCell a.b.arena (slotBase a.b + 184) := e.geometry.slot_cell 184 (by decide) (by decide)
  have word93_0 : wordAt (bytes a s) (slotBase a.b + 184) = BitVec.ofNat 64 (slotWord a.b m 184) := by
    have eq := c.view.slot_read e.geometry 184 (by decide)
    exact eq
  have val93 : mappedBytes (mapping a s) (slotBase a.b + 184) 8 = BitVec.ofNat 64 (slotWord a.b m 184) :=
    (mappedWord (m := bytes a s) input93_0.fit rfl).trans word93_0
  obtain ⟨r93,p94⟩ := one_load8 e p93 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src93 184 rfl (slotBase a.b + 184) rfl
    ⟨by decide,input93_0.align,.inr (.inr (.inl input93_0.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val93] at r93 p94
  let u94 := regStep load.actualEntry 282 s 17 (BitVec.ofNat 64 (slotWord a.b m 184))
  change At (a := a) load u94 286 at p94
  have w93 : HasWord u94 17 (BitVec.ofNat 64 (slotWord a.b m 184)) := word_set (validReg _ (by decide)) _
  have c94 : Epilogue a (m) u94 := ⟨c.frame.mem p94.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have b94 : HasWord u94 10 (slotBase a.b + 104) := q.dst.regKeep (by decide)
  have see94 : reg u94 .x10 = slotBase a.b + 104 := by
    have val : u94.regs.get? .x10 = some (slotBase a.b + 104) := b94
    simp [reg,val]
  have cell94_0 : LimitCell a.b.arena (slotBase a.b + 128) := by
    exact e.geometry.slot_cell 128 (by decide) (by decide)
  have ok94 : canWrite a.b (slotBase a.b + 128) 8 := ⟨by decide,cell94_0.align,.inr (.inl cell94_0.hit)⟩
  have val94 : HasWord u94 17 (BitVec.ofNat 64 (slotWord a.b m 184)) := w93
  let u95 := storeStep load.actualEntry 286 u94 (a.physical (slotBase a.b + 128)) 8 ((BitVec.ofNat 64 (slotWord a.b m 184)).setWidth 64)
  obtain ⟨r94,p95⟩ := one_store8 e p94 (by decide) (base := 10) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 128) b94 val94 24 rfl (by rw [BitVec.add_assoc]; rfl) ok94 cell94_0.align
  change At (a := a) load u95 290 at p95
  have c95 : Epilogue a (written (m) (slotBase a.b + 128) (BitVec.ofNat 64 (slotWord a.b m 184))) u95 :=
    c94.store e (.inl cell94_0.hit) cell94_0.align (off := 286) _ p95.frame
  have run := r93.append (r94)
  refine ⟨u95,?_,⟨⟨c95,((q.plan.conn).regKeep (by decide)).storeKeep,((q.plan.src).regKeep (by decide)).storeKeep,((q.plan.output).regKeep (by decide)).storeKeep,((q.plan.next).regKeep (by decide)).storeKeep,((q.plan.seq).regKeep (by decide)).storeKeep,((q.plan.prior).regKeep (by decide)).storeKeep,((q.plan.len).regKeep (by decide)).storeKeep,((q.plan.queued).regKeep (by decide)).storeKeep,((q.plan.live).regKeep (by decide)).storeKeep,((q.plan.spare).regKeep (by decide)).storeKeep,q.plan.init.write.store⟩,((q.dst).regKeep (by decide)).storeKeep⟩,p95⟩
  simpa only [observe,promote24Log,List.cons_append,List.nil_append,e.entry,e.width,show93,see94,BitVec.add_assoc] using run

def promote32Log (p : Buffers) : List Event :=
  [⟨p.entry + 290, 4, [(.read, slotBase p + 192, 8)]⟩,
   ⟨p.entry + 294, 4, [(.write, slotBase p + 136, 8)]⟩]

theorem promote32 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p95 : At (a := a) load s 290) :
    ∃ t, Runs a (promote32Log a.b) s t ∧ Destination a h d id (moveWord a.b m 32) 104 t ∧
      At (a := a) load t 298 := by
  have c := q.plan.base
  have src95 : HasWord s 9 (slotBase a.b) := q.plan.conn
  have show95 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := src95
    simp [reg,val]
  have input95_0 : LimitCell a.b.arena (slotBase a.b + 192) := e.geometry.slot_cell 192 (by decide) (by decide)
  have word95_0 : wordAt (bytes a s) (slotBase a.b + 192) = BitVec.ofNat 64 (slotWord a.b m 192) := by
    have eq := c.view.slot_read e.geometry 192 (by decide)
    exact eq
  have val95 : mappedBytes (mapping a s) (slotBase a.b + 192) 8 = BitVec.ofNat 64 (slotWord a.b m 192) :=
    (mappedWord (m := bytes a s) input95_0.fit rfl).trans word95_0
  obtain ⟨r95,p96⟩ := one_load8 e p95 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src95 192 rfl (slotBase a.b + 192) rfl
    ⟨by decide,input95_0.align,.inr (.inr (.inl input95_0.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val95] at r95 p96
  let u96 := regStep load.actualEntry 290 s 17 (BitVec.ofNat 64 (slotWord a.b m 192))
  change At (a := a) load u96 294 at p96
  have w95 : HasWord u96 17 (BitVec.ofNat 64 (slotWord a.b m 192)) := word_set (validReg _ (by decide)) _
  have c96 : Epilogue a (m) u96 := ⟨c.frame.mem p96.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have b96 : HasWord u96 10 (slotBase a.b + 104) := q.dst.regKeep (by decide)
  have see96 : reg u96 .x10 = slotBase a.b + 104 := by
    have val : u96.regs.get? .x10 = some (slotBase a.b + 104) := b96
    simp [reg,val]
  have cell96_0 : LimitCell a.b.arena (slotBase a.b + 136) := by
    exact e.geometry.slot_cell 136 (by decide) (by decide)
  have ok96 : canWrite a.b (slotBase a.b + 136) 8 := ⟨by decide,cell96_0.align,.inr (.inl cell96_0.hit)⟩
  have val96 : HasWord u96 17 (BitVec.ofNat 64 (slotWord a.b m 192)) := w95
  let u97 := storeStep load.actualEntry 294 u96 (a.physical (slotBase a.b + 136)) 8 ((BitVec.ofNat 64 (slotWord a.b m 192)).setWidth 64)
  obtain ⟨r96,p97⟩ := one_store8 e p96 (by decide) (base := 10) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 136) b96 val96 32 rfl (by rw [BitVec.add_assoc]; rfl) ok96 cell96_0.align
  change At (a := a) load u97 298 at p97
  have c97 : Epilogue a (written (m) (slotBase a.b + 136) (BitVec.ofNat 64 (slotWord a.b m 192))) u97 :=
    c96.store e (.inl cell96_0.hit) cell96_0.align (off := 294) _ p97.frame
  have run := r95.append (r96)
  refine ⟨u97,?_,⟨⟨c97,((q.plan.conn).regKeep (by decide)).storeKeep,((q.plan.src).regKeep (by decide)).storeKeep,((q.plan.output).regKeep (by decide)).storeKeep,((q.plan.next).regKeep (by decide)).storeKeep,((q.plan.seq).regKeep (by decide)).storeKeep,((q.plan.prior).regKeep (by decide)).storeKeep,((q.plan.len).regKeep (by decide)).storeKeep,((q.plan.queued).regKeep (by decide)).storeKeep,((q.plan.live).regKeep (by decide)).storeKeep,((q.plan.spare).regKeep (by decide)).storeKeep,q.plan.init.write.store⟩,((q.dst).regKeep (by decide)).storeKeep⟩,p97⟩
  simpa only [observe,promote32Log,List.cons_append,List.nil_append,e.entry,e.width,show95,see96,BitVec.add_assoc] using run

def promote40Log (p : Buffers) : List Event :=
  [⟨p.entry + 298, 4, [(.read, slotBase p + 200, 8)]⟩,
   ⟨p.entry + 302, 4, [(.write, slotBase p + 144, 8)]⟩]

theorem promote40 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p97 : At (a := a) load s 298) :
    ∃ t, Runs a (promote40Log a.b) s t ∧ Destination a h d id (moveWord a.b m 40) 104 t ∧
      At (a := a) load t 306 := by
  have c := q.plan.base
  have src97 : HasWord s 9 (slotBase a.b) := q.plan.conn
  have show97 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := src97
    simp [reg,val]
  have input97_0 : LimitCell a.b.arena (slotBase a.b + 200) := e.geometry.slot_cell 200 (by decide) (by decide)
  have word97_0 : wordAt (bytes a s) (slotBase a.b + 200) = BitVec.ofNat 64 (slotWord a.b m 200) := by
    have eq := c.view.slot_read e.geometry 200 (by decide)
    exact eq
  have val97 : mappedBytes (mapping a s) (slotBase a.b + 200) 8 = BitVec.ofNat 64 (slotWord a.b m 200) :=
    (mappedWord (m := bytes a s) input97_0.fit rfl).trans word97_0
  obtain ⟨r97,p98⟩ := one_load8 e p97 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src97 200 rfl (slotBase a.b + 200) rfl
    ⟨by decide,input97_0.align,.inr (.inr (.inl input97_0.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val97] at r97 p98
  let u98 := regStep load.actualEntry 298 s 17 (BitVec.ofNat 64 (slotWord a.b m 200))
  change At (a := a) load u98 302 at p98
  have w97 : HasWord u98 17 (BitVec.ofNat 64 (slotWord a.b m 200)) := word_set (validReg _ (by decide)) _
  have c98 : Epilogue a (m) u98 := ⟨c.frame.mem p98.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have b98 : HasWord u98 10 (slotBase a.b + 104) := q.dst.regKeep (by decide)
  have see98 : reg u98 .x10 = slotBase a.b + 104 := by
    have val : u98.regs.get? .x10 = some (slotBase a.b + 104) := b98
    simp [reg,val]
  have cell98_0 : LimitCell a.b.arena (slotBase a.b + 144) := by
    exact e.geometry.slot_cell 144 (by decide) (by decide)
  have ok98 : canWrite a.b (slotBase a.b + 144) 8 := ⟨by decide,cell98_0.align,.inr (.inl cell98_0.hit)⟩
  have val98 : HasWord u98 17 (BitVec.ofNat 64 (slotWord a.b m 200)) := w97
  let u99 := storeStep load.actualEntry 302 u98 (a.physical (slotBase a.b + 144)) 8 ((BitVec.ofNat 64 (slotWord a.b m 200)).setWidth 64)
  obtain ⟨r98,p99⟩ := one_store8 e p98 (by decide) (base := 10) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 144) b98 val98 40 rfl (by rw [BitVec.add_assoc]; rfl) ok98 cell98_0.align
  change At (a := a) load u99 306 at p99
  have c99 : Epilogue a (written (m) (slotBase a.b + 144) (BitVec.ofNat 64 (slotWord a.b m 200))) u99 :=
    c98.store e (.inl cell98_0.hit) cell98_0.align (off := 302) _ p99.frame
  have run := r97.append (r98)
  refine ⟨u99,?_,⟨⟨c99,((q.plan.conn).regKeep (by decide)).storeKeep,((q.plan.src).regKeep (by decide)).storeKeep,((q.plan.output).regKeep (by decide)).storeKeep,((q.plan.next).regKeep (by decide)).storeKeep,((q.plan.seq).regKeep (by decide)).storeKeep,((q.plan.prior).regKeep (by decide)).storeKeep,((q.plan.len).regKeep (by decide)).storeKeep,((q.plan.queued).regKeep (by decide)).storeKeep,((q.plan.live).regKeep (by decide)).storeKeep,((q.plan.spare).regKeep (by decide)).storeKeep,q.plan.init.write.store⟩,((q.dst).regKeep (by decide)).storeKeep⟩,p99⟩
  simpa only [observe,promote40Log,List.cons_append,List.nil_append,e.entry,e.width,show97,see98,BitVec.add_assoc] using run

def promote48Log (p : Buffers) : List Event :=
  [⟨p.entry + 306, 4, [(.read, slotBase p + 208, 8)]⟩,
   ⟨p.entry + 310, 4, [(.write, slotBase p + 152, 8)]⟩]

theorem promote48 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p99 : At (a := a) load s 306) :
    ∃ t, Runs a (promote48Log a.b) s t ∧ Destination a h d id (moveWord a.b m 48) 104 t ∧
      At (a := a) load t 314 := by
  have c := q.plan.base
  have src99 : HasWord s 9 (slotBase a.b) := q.plan.conn
  have show99 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := src99
    simp [reg,val]
  have input99_0 : LimitCell a.b.arena (slotBase a.b + 208) := e.geometry.slot_cell 208 (by decide) (by decide)
  have word99_0 : wordAt (bytes a s) (slotBase a.b + 208) = BitVec.ofNat 64 (slotWord a.b m 208) := by
    have eq := c.view.slot_read e.geometry 208 (by decide)
    exact eq
  have val99 : mappedBytes (mapping a s) (slotBase a.b + 208) 8 = BitVec.ofNat 64 (slotWord a.b m 208) :=
    (mappedWord (m := bytes a s) input99_0.fit rfl).trans word99_0
  obtain ⟨r99,p100⟩ := one_load8 e p99 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src99 208 rfl (slotBase a.b + 208) rfl
    ⟨by decide,input99_0.align,.inr (.inr (.inl input99_0.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val99] at r99 p100
  let u100 := regStep load.actualEntry 306 s 17 (BitVec.ofNat 64 (slotWord a.b m 208))
  change At (a := a) load u100 310 at p100
  have w99 : HasWord u100 17 (BitVec.ofNat 64 (slotWord a.b m 208)) := word_set (validReg _ (by decide)) _
  have c100 : Epilogue a (m) u100 := ⟨c.frame.mem p100.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have b100 : HasWord u100 10 (slotBase a.b + 104) := q.dst.regKeep (by decide)
  have see100 : reg u100 .x10 = slotBase a.b + 104 := by
    have val : u100.regs.get? .x10 = some (slotBase a.b + 104) := b100
    simp [reg,val]
  have cell100_0 : LimitCell a.b.arena (slotBase a.b + 152) := by
    exact e.geometry.slot_cell 152 (by decide) (by decide)
  have ok100 : canWrite a.b (slotBase a.b + 152) 8 := ⟨by decide,cell100_0.align,.inr (.inl cell100_0.hit)⟩
  have val100 : HasWord u100 17 (BitVec.ofNat 64 (slotWord a.b m 208)) := w99
  let u101 := storeStep load.actualEntry 310 u100 (a.physical (slotBase a.b + 152)) 8 ((BitVec.ofNat 64 (slotWord a.b m 208)).setWidth 64)
  obtain ⟨r100,p101⟩ := one_store8 e p100 (by decide) (base := 10) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 152) b100 val100 48 rfl (by rw [BitVec.add_assoc]; rfl) ok100 cell100_0.align
  change At (a := a) load u101 314 at p101
  have c101 : Epilogue a (written (m) (slotBase a.b + 152) (BitVec.ofNat 64 (slotWord a.b m 208))) u101 :=
    c100.store e (.inl cell100_0.hit) cell100_0.align (off := 310) _ p101.frame
  have run := r99.append (r100)
  refine ⟨u101,?_,⟨⟨c101,((q.plan.conn).regKeep (by decide)).storeKeep,((q.plan.src).regKeep (by decide)).storeKeep,((q.plan.output).regKeep (by decide)).storeKeep,((q.plan.next).regKeep (by decide)).storeKeep,((q.plan.seq).regKeep (by decide)).storeKeep,((q.plan.prior).regKeep (by decide)).storeKeep,((q.plan.len).regKeep (by decide)).storeKeep,((q.plan.queued).regKeep (by decide)).storeKeep,((q.plan.live).regKeep (by decide)).storeKeep,((q.plan.spare).regKeep (by decide)).storeKeep,q.plan.init.write.store⟩,((q.dst).regKeep (by decide)).storeKeep⟩,p101⟩
  simpa only [observe,promote48Log,List.cons_append,List.nil_append,e.entry,e.width,show99,see100,BitVec.add_assoc] using run

def promoteLog (p : Buffers) :=
  promote0Log p ++ promote8Log p ++ promote16Log p ++ promote24Log p ++ promote32Log p ++ promote40Log p ++ promote48Log p

theorem promoteRecord (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (pc : At (a := a) load s 258) :
    ∃ t, Runs a (promoteLog a.b) s t ∧ Planned a h d id (promote a.b m) t ∧
      At (a := a) load t 314 := by
  obtain ⟨v0,r0,q0,p0⟩ := promote0 e q pc
  obtain ⟨v8,r8,q8,p8⟩ := promote8 e q0 p0
  obtain ⟨v16,r16,q16,p16⟩ := promote16 e q8 p8
  obtain ⟨v24,r24,q24,p24⟩ := promote24 e q16 p16
  obtain ⟨v32,r32,q32,p32⟩ := promote32 e q24 p24
  obtain ⟨v40,r40,q40,p40⟩ := promote40 e q32 p32
  obtain ⟨v48,r48,q48,p48⟩ := promote48 e q40 p40
  exact ⟨v48,((((((r0.append r8).append r16).append r24).append r32).append r40).append r48),q48.plan,p48⟩

end Quic.FrameNewCid.RISCV64
