import Proofs.QuicFrameNewCidPromotion
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Destination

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

def promote0Log (p : Buffers) : List Event :=
  [⟨p.entry + 352, 4, [(.read, slotBase p + 160, 16)]⟩,
   ⟨p.entry + 356, 4, [(.write, slotBase p + 104, 16)]⟩]

theorem promote0 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p88 : At a s 352) :
    ∃ t, Runs a (promote0Log a.b) s t ∧ Destination a h d id (moveWord a.b (moveWord a.b m 0) 8) 104 t ∧
      At a t 360 := by
  have c := q.plan.base
  have src88 : reg s 19 = slotBase a.b := q.plan.conn
  have input88_0 : LimitCell a.b.arena (slotBase a.b + 160) := e.geometry.slot_cell 160 (by decide) (by decide)
  have word88_0 : wordAt (bytes s.mem) (slotBase a.b + 160) = BitVec.ofNat 64 (slotWord a.b m 160) := by
    have eq := c.view.slot_read e.geometry 160 (by decide)
    exact eq
  have readPtr88_0 : reg s 19 + 160 = (slotBase a.b + 160) := by
    rw [src88]
    all_goals simp [BitVec.add_assoc]
  have permitRead88_0 : s.mem.canRead (reg s 19 + 160) 8 = true := by
    rw [readPtr88_0]
    exact MemoryFrame.readable p88.frame _ _ (e.arenaRead _ _ input88_0.hit)
  have got88_0 : s.mem.read64 (reg s 19 + 160) = BitVec.ofNat 64 (slotWord a.b m 160) := by
    rw [readPtr88_0]
    exact (read_word _ _ input88_0.fit).trans word88_0
  have input88_1 : LimitCell a.b.arena (slotBase a.b + 168) := e.geometry.slot_cell 168 (by decide) (by decide)
  have word88_1 : wordAt (bytes s.mem) (slotBase a.b + 168) = BitVec.ofNat 64 (slotWord a.b m 168) := by
    have eq := c.view.slot_read e.geometry 168 (by decide)
    exact eq
  have readPtr88_1 : reg s 19 + 160 + 8 = (slotBase a.b + 168) := by
    rw [src88]
    all_goals simp [BitVec.add_assoc]
  have permitRead88_1 : s.mem.canRead (reg s 19 + 160 + 8) 8 = true := by
    rw [readPtr88_1]
    exact MemoryFrame.readable p88.frame _ _ (e.arenaRead _ _ input88_1.hit)
  have got88_1 : s.mem.read64 (reg s 19 + 160 + 8) = BitVec.ofNat 64 (slotWord a.b m 168) := by
    rw [readPtr88_1]
    exact (read_word _ _ input88_1.fit).trans word88_1
  let u89 := opa94a2a67 s
  have r88 := site88 e p88 permitRead88_0 permitRead88_1
  have p89 : At a u89 356 := by
    refine ⟨?_,p88.live,p88.frame⟩
    change s.pc + 4 = _
    rw [p88.pc,BitVec.add_assoc]
    rfl
  have c89 : Epilogue a m u89 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have b89 : reg u89 8 = slotBase a.b + 104 := q.dst
  have cell89_0 : LimitCell a.b.arena (slotBase a.b + 104) := by
    exact e.geometry.slot_cell 104 (by decide) (by decide)
  have pos89_0 : reg u89 8 = (slotBase a.b + 104) := by
    rw [b89]
    all_goals simp [BitVec.add_assoc]
  have permit89_0 : u89.mem.canWrite (reg u89 8) 8 = true := by
    rw [pos89_0]
    exact p89.frame.arenaWrite e cell89_0.hit
  have val89_0 : reg u89 7 = BitVec.ofNat 64 (slotWord a.b m 160) := got88_0
  let mid89_0 := storeMem u89 (reg u89 8) (reg u89 7)
  have kept89_0 : Epilogue a (written (m) (slotBase a.b + 104) (BitVec.ofNat 64 (slotWord a.b m 160))) mid89_0 := by
    unfold mid89_0
    rw [pos89_0,val89_0]
    exact c89.store e (.inl cell89_0.hit) _
  have cell89_1 : LimitCell a.b.arena (slotBase a.b + 112) := by
    exact e.geometry.slot_cell 112 (by decide) (by decide)
  have pos89_1 : reg u89 8 + 8 = (slotBase a.b + 112) := by
    rw [b89]
    all_goals simp [BitVec.add_assoc]
  have permit89_1 : u89.mem.canWrite (reg u89 8 + 8) 8 = true := by
    rw [pos89_1]
    exact p89.frame.arenaWrite e cell89_1.hit
  have val89_1 : reg u89 10 = BitVec.ofNat 64 (slotWord a.b m 168) := got88_1
  let mid89_1 := storeMem mid89_0 (reg u89 8 + 8) (reg u89 10)
  have kept89_1 : Epilogue a (written (written (m) (slotBase a.b + 104) (BitVec.ofNat 64 (slotWord a.b m 160))) (slotBase a.b + 112) (BitVec.ofNat 64 (slotWord a.b m 168))) mid89_1 := by
    unfold mid89_1
    rw [pos89_1,val89_1]
    exact kept89_0.store e (.inl cell89_1.hit) _
  let u90 := opa9002907 u89
  have r89 := site89 e p89 permit89_0 permit89_1
  have c90 : Epilogue a (written (written (m) (slotBase a.b + 104) (BitVec.ofNat 64 (slotWord a.b m 160))) (slotBase a.b + 112) (BitVec.ofNat 64 (slotWord a.b m 168))) u90 := ⟨kept89_1.frame,kept89_1.view,kept89_1.spill,kept89_1.live,kept89_1.vector,kept89_1.thread,kept89_1.fpsr,kept89_1.reserved,kept89_1.x25,kept89_1.x26,kept89_1.x27,kept89_1.x28,kept89_1.sp⟩
  have p90 : At a u90 360 := by
    refine c90.atPC ?_
    change u89.pc + 4 = _
    rw [p89.pc,BitVec.add_assoc]
    rfl
  have run := r88.append (r89)
  have both : moveWord a.b (moveWord a.b m 0) 8 =
      saveWord a.b (moveWord a.b m 0) 112 (slotWord a.b m 168) :=
    move_pair e.geometry m 0 (by decide)
  rw [both]
  refine ⟨u90,?_,⟨⟨c90,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p90⟩
  simpa only [observe,promote0Log,List.cons_append,List.nil_append,src88,b89,BitVec.add_assoc] using run

def promote16Log (p : Buffers) : List Event :=
  [⟨p.entry + 360, 4, [(.read, slotBase p + 176, 16)]⟩,
   ⟨p.entry + 364, 4, [(.write, slotBase p + 120, 16)]⟩]

theorem promote16 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p90 : At a s 360) :
    ∃ t, Runs a (promote16Log a.b) s t ∧ Destination a h d id (moveWord a.b (moveWord a.b m 16) 24) 104 t ∧
      At a t 368 := by
  have c := q.plan.base
  have src90 : reg s 19 = slotBase a.b := q.plan.conn
  have input90_0 : LimitCell a.b.arena (slotBase a.b + 176) := e.geometry.slot_cell 176 (by decide) (by decide)
  have word90_0 : wordAt (bytes s.mem) (slotBase a.b + 176) = BitVec.ofNat 64 (slotWord a.b m 176) := by
    have eq := c.view.slot_read e.geometry 176 (by decide)
    exact eq
  have readPtr90_0 : reg s 19 + 176 = (slotBase a.b + 176) := by
    rw [src90]
    all_goals simp [BitVec.add_assoc]
  have permitRead90_0 : s.mem.canRead (reg s 19 + 176) 8 = true := by
    rw [readPtr90_0]
    exact MemoryFrame.readable p90.frame _ _ (e.arenaRead _ _ input90_0.hit)
  have got90_0 : s.mem.read64 (reg s 19 + 176) = BitVec.ofNat 64 (slotWord a.b m 176) := by
    rw [readPtr90_0]
    exact (read_word _ _ input90_0.fit).trans word90_0
  have input90_1 : LimitCell a.b.arena (slotBase a.b + 184) := e.geometry.slot_cell 184 (by decide) (by decide)
  have word90_1 : wordAt (bytes s.mem) (slotBase a.b + 184) = BitVec.ofNat 64 (slotWord a.b m 184) := by
    have eq := c.view.slot_read e.geometry 184 (by decide)
    exact eq
  have readPtr90_1 : reg s 19 + 176 + 8 = (slotBase a.b + 184) := by
    rw [src90]
    all_goals simp [BitVec.add_assoc]
  have permitRead90_1 : s.mem.canRead (reg s 19 + 176 + 8) 8 = true := by
    rw [readPtr90_1]
    exact MemoryFrame.readable p90.frame _ _ (e.arenaRead _ _ input90_1.hit)
  have got90_1 : s.mem.read64 (reg s 19 + 176 + 8) = BitVec.ofNat 64 (slotWord a.b m 184) := by
    rw [readPtr90_1]
    exact (read_word _ _ input90_1.fit).trans word90_1
  let u91 := opa94b2a67 s
  have r90 := site90 e p90 permitRead90_0 permitRead90_1
  have p91 : At a u91 364 := by
    refine ⟨?_,p90.live,p90.frame⟩
    change s.pc + 4 = _
    rw [p90.pc,BitVec.add_assoc]
    rfl
  have c91 : Epilogue a m u91 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have b91 : reg u91 8 = slotBase a.b + 104 := q.dst
  have cell91_0 : LimitCell a.b.arena (slotBase a.b + 120) := by
    exact e.geometry.slot_cell 120 (by decide) (by decide)
  have pos91_0 : reg u91 8 + 16 = (slotBase a.b + 120) := by
    rw [b91]
    all_goals simp [BitVec.add_assoc]
  have permit91_0 : u91.mem.canWrite (reg u91 8 + 16) 8 = true := by
    rw [pos91_0]
    exact p91.frame.arenaWrite e cell91_0.hit
  have val91_0 : reg u91 7 = BitVec.ofNat 64 (slotWord a.b m 176) := got90_0
  let mid91_0 := storeMem u91 (reg u91 8 + 16) (reg u91 7)
  have kept91_0 : Epilogue a (written (m) (slotBase a.b + 120) (BitVec.ofNat 64 (slotWord a.b m 176))) mid91_0 := by
    unfold mid91_0
    rw [pos91_0,val91_0]
    exact c91.store e (.inl cell91_0.hit) _
  have cell91_1 : LimitCell a.b.arena (slotBase a.b + 128) := by
    exact e.geometry.slot_cell 128 (by decide) (by decide)
  have pos91_1 : reg u91 8 + 16 + 8 = (slotBase a.b + 128) := by
    rw [b91]
    all_goals simp [BitVec.add_assoc]
  have permit91_1 : u91.mem.canWrite (reg u91 8 + 16 + 8) 8 = true := by
    rw [pos91_1]
    exact p91.frame.arenaWrite e cell91_1.hit
  have val91_1 : reg u91 10 = BitVec.ofNat 64 (slotWord a.b m 184) := got90_1
  let mid91_1 := storeMem mid91_0 (reg u91 8 + 16 + 8) (reg u91 10)
  have kept91_1 : Epilogue a (written (written (m) (slotBase a.b + 120) (BitVec.ofNat 64 (slotWord a.b m 176))) (slotBase a.b + 128) (BitVec.ofNat 64 (slotWord a.b m 184))) mid91_1 := by
    unfold mid91_1
    rw [pos91_1,val91_1]
    exact kept91_0.store e (.inl cell91_1.hit) _
  let u92 := opa9012907 u91
  have r91 := site91 e p91 permit91_0 permit91_1
  have c92 : Epilogue a (written (written (m) (slotBase a.b + 120) (BitVec.ofNat 64 (slotWord a.b m 176))) (slotBase a.b + 128) (BitVec.ofNat 64 (slotWord a.b m 184))) u92 := ⟨kept91_1.frame,kept91_1.view,kept91_1.spill,kept91_1.live,kept91_1.vector,kept91_1.thread,kept91_1.fpsr,kept91_1.reserved,kept91_1.x25,kept91_1.x26,kept91_1.x27,kept91_1.x28,kept91_1.sp⟩
  have p92 : At a u92 368 := by
    refine c92.atPC ?_
    change u91.pc + 4 = _
    rw [p91.pc,BitVec.add_assoc]
    rfl
  have run := r90.append (r91)
  have both : moveWord a.b (moveWord a.b m 16) 24 =
      saveWord a.b (moveWord a.b m 16) 128 (slotWord a.b m 184) :=
    move_pair e.geometry m 16 (by decide)
  rw [both]
  refine ⟨u92,?_,⟨⟨c92,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p92⟩
  simpa only [observe,promote16Log,List.cons_append,List.nil_append,src90,b91,BitVec.add_assoc] using run

def promote32Log (p : Buffers) : List Event :=
  [⟨p.entry + 368, 4, [(.read, slotBase p + 192, 16)]⟩,
   ⟨p.entry + 372, 4, [(.write, slotBase p + 136, 16)]⟩]

theorem promote32 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p92 : At a s 368) :
    ∃ t, Runs a (promote32Log a.b) s t ∧ Destination a h d id (moveWord a.b (moveWord a.b m 32) 40) 104 t ∧
      At a t 376 := by
  have c := q.plan.base
  have src92 : reg s 19 = slotBase a.b := q.plan.conn
  have input92_0 : LimitCell a.b.arena (slotBase a.b + 192) := e.geometry.slot_cell 192 (by decide) (by decide)
  have word92_0 : wordAt (bytes s.mem) (slotBase a.b + 192) = BitVec.ofNat 64 (slotWord a.b m 192) := by
    have eq := c.view.slot_read e.geometry 192 (by decide)
    exact eq
  have readPtr92_0 : reg s 19 + 192 = (slotBase a.b + 192) := by
    rw [src92]
    all_goals simp [BitVec.add_assoc]
  have permitRead92_0 : s.mem.canRead (reg s 19 + 192) 8 = true := by
    rw [readPtr92_0]
    exact MemoryFrame.readable p92.frame _ _ (e.arenaRead _ _ input92_0.hit)
  have got92_0 : s.mem.read64 (reg s 19 + 192) = BitVec.ofNat 64 (slotWord a.b m 192) := by
    rw [readPtr92_0]
    exact (read_word _ _ input92_0.fit).trans word92_0
  have input92_1 : LimitCell a.b.arena (slotBase a.b + 200) := e.geometry.slot_cell 200 (by decide) (by decide)
  have word92_1 : wordAt (bytes s.mem) (slotBase a.b + 200) = BitVec.ofNat 64 (slotWord a.b m 200) := by
    have eq := c.view.slot_read e.geometry 200 (by decide)
    exact eq
  have readPtr92_1 : reg s 19 + 192 + 8 = (slotBase a.b + 200) := by
    rw [src92]
    all_goals simp [BitVec.add_assoc]
  have permitRead92_1 : s.mem.canRead (reg s 19 + 192 + 8) 8 = true := by
    rw [readPtr92_1]
    exact MemoryFrame.readable p92.frame _ _ (e.arenaRead _ _ input92_1.hit)
  have got92_1 : s.mem.read64 (reg s 19 + 192 + 8) = BitVec.ofNat 64 (slotWord a.b m 200) := by
    rw [readPtr92_1]
    exact (read_word _ _ input92_1.fit).trans word92_1
  let u93 := opa94c2a67 s
  have r92 := site92 e p92 permitRead92_0 permitRead92_1
  have p93 : At a u93 372 := by
    refine ⟨?_,p92.live,p92.frame⟩
    change s.pc + 4 = _
    rw [p92.pc,BitVec.add_assoc]
    rfl
  have c93 : Epilogue a m u93 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have b93 : reg u93 8 = slotBase a.b + 104 := q.dst
  have cell93_0 : LimitCell a.b.arena (slotBase a.b + 136) := by
    exact e.geometry.slot_cell 136 (by decide) (by decide)
  have pos93_0 : reg u93 8 + 32 = (slotBase a.b + 136) := by
    rw [b93]
    all_goals simp [BitVec.add_assoc]
  have permit93_0 : u93.mem.canWrite (reg u93 8 + 32) 8 = true := by
    rw [pos93_0]
    exact p93.frame.arenaWrite e cell93_0.hit
  have val93_0 : reg u93 7 = BitVec.ofNat 64 (slotWord a.b m 192) := got92_0
  let mid93_0 := storeMem u93 (reg u93 8 + 32) (reg u93 7)
  have kept93_0 : Epilogue a (written (m) (slotBase a.b + 136) (BitVec.ofNat 64 (slotWord a.b m 192))) mid93_0 := by
    unfold mid93_0
    rw [pos93_0,val93_0]
    exact c93.store e (.inl cell93_0.hit) _
  have cell93_1 : LimitCell a.b.arena (slotBase a.b + 144) := by
    exact e.geometry.slot_cell 144 (by decide) (by decide)
  have pos93_1 : reg u93 8 + 32 + 8 = (slotBase a.b + 144) := by
    rw [b93]
    all_goals simp [BitVec.add_assoc]
  have permit93_1 : u93.mem.canWrite (reg u93 8 + 32 + 8) 8 = true := by
    rw [pos93_1]
    exact p93.frame.arenaWrite e cell93_1.hit
  have val93_1 : reg u93 10 = BitVec.ofNat 64 (slotWord a.b m 200) := got92_1
  let mid93_1 := storeMem mid93_0 (reg u93 8 + 32 + 8) (reg u93 10)
  have kept93_1 : Epilogue a (written (written (m) (slotBase a.b + 136) (BitVec.ofNat 64 (slotWord a.b m 192))) (slotBase a.b + 144) (BitVec.ofNat 64 (slotWord a.b m 200))) mid93_1 := by
    unfold mid93_1
    rw [pos93_1,val93_1]
    exact kept93_0.store e (.inl cell93_1.hit) _
  let u94 := opa9022907 u93
  have r93 := site93 e p93 permit93_0 permit93_1
  have c94 : Epilogue a (written (written (m) (slotBase a.b + 136) (BitVec.ofNat 64 (slotWord a.b m 192))) (slotBase a.b + 144) (BitVec.ofNat 64 (slotWord a.b m 200))) u94 := ⟨kept93_1.frame,kept93_1.view,kept93_1.spill,kept93_1.live,kept93_1.vector,kept93_1.thread,kept93_1.fpsr,kept93_1.reserved,kept93_1.x25,kept93_1.x26,kept93_1.x27,kept93_1.x28,kept93_1.sp⟩
  have p94 : At a u94 376 := by
    refine c94.atPC ?_
    change u93.pc + 4 = _
    rw [p93.pc,BitVec.add_assoc]
    rfl
  have run := r92.append (r93)
  have both : moveWord a.b (moveWord a.b m 32) 40 =
      saveWord a.b (moveWord a.b m 32) 144 (slotWord a.b m 200) :=
    move_pair e.geometry m 32 (by decide)
  rw [both]
  refine ⟨u94,?_,⟨⟨c94,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p94⟩
  simpa only [observe,promote32Log,List.cons_append,List.nil_append,src92,b93,BitVec.add_assoc] using run

def promote48Log (p : Buffers) : List Event :=
  [⟨p.entry + 376, 4, [(.read, slotBase p + 208, 8)]⟩,
   ⟨p.entry + 380, 4, [(.write, slotBase p + 152, 8)]⟩]

theorem promote48 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p94 : At a s 376) :
    ∃ t, Runs a (promote48Log a.b) s t ∧ Destination a h d id (moveWord a.b m 48) 104 t ∧
      At a t 384 := by
  have c := q.plan.base
  have src94 : reg s 19 = slotBase a.b := q.plan.conn
  have input94_0 : LimitCell a.b.arena (slotBase a.b + 208) := e.geometry.slot_cell 208 (by decide) (by decide)
  have word94_0 : wordAt (bytes s.mem) (slotBase a.b + 208) = BitVec.ofNat 64 (slotWord a.b m 208) := by
    have eq := c.view.slot_read e.geometry 208 (by decide)
    exact eq
  have readPtr94_0 : reg s 19 + 208 = (slotBase a.b + 208) := by
    rw [src94]
    all_goals simp [BitVec.add_assoc]
  have permitRead94_0 : s.mem.canRead (reg s 19 + 208) 8 = true := by
    rw [readPtr94_0]
    exact MemoryFrame.readable p94.frame _ _ (e.arenaRead _ _ input94_0.hit)
  have got94_0 : s.mem.read64 (reg s 19 + 208) = BitVec.ofNat 64 (slotWord a.b m 208) := by
    rw [readPtr94_0]
    exact (read_word _ _ input94_0.fit).trans word94_0
  let u95 := opf9406a67 s
  have r94 := site94 e p94 permitRead94_0
  have p95 : At a u95 380 := by
    refine ⟨?_,p94.live,p94.frame⟩
    change s.pc + 4 = _
    rw [p94.pc,BitVec.add_assoc]
    rfl
  have c95 : Epilogue a m u95 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have b95 : reg u95 8 = slotBase a.b + 104 := q.dst
  have cell95_0 : LimitCell a.b.arena (slotBase a.b + 152) := by
    exact e.geometry.slot_cell 152 (by decide) (by decide)
  have pos95_0 : reg u95 8 + 48 = (slotBase a.b + 152) := by
    rw [b95]
    all_goals simp [BitVec.add_assoc]
  have permit95_0 : u95.mem.canWrite (reg u95 8 + 48) 8 = true := by
    rw [pos95_0]
    exact p95.frame.arenaWrite e cell95_0.hit
  have val95_0 : reg u95 7 = BitVec.ofNat 64 (slotWord a.b m 208) := got94_0
  let mid95_0 := storeMem u95 (reg u95 8 + 48) (reg u95 7)
  have kept95_0 : Epilogue a (written (m) (slotBase a.b + 152) (BitVec.ofNat 64 (slotWord a.b m 208))) mid95_0 := by
    unfold mid95_0
    rw [pos95_0,val95_0]
    exact c95.store e (.inl cell95_0.hit) _
  let u96 := opf9001907 u95
  have r95 := site95 e p95 permit95_0
  have c96 : Epilogue a (written (m) (slotBase a.b + 152) (BitVec.ofNat 64 (slotWord a.b m 208))) u96 := ⟨kept95_0.frame,kept95_0.view,kept95_0.spill,kept95_0.live,kept95_0.vector,kept95_0.thread,kept95_0.fpsr,kept95_0.reserved,kept95_0.x25,kept95_0.x26,kept95_0.x27,kept95_0.x28,kept95_0.sp⟩
  have p96 : At a u96 384 := by
    refine c96.atPC ?_
    change u95.pc + 4 = _
    rw [p95.pc,BitVec.add_assoc]
    rfl
  have run := r94.append (r95)
  refine ⟨u96,?_,⟨⟨c96,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p96⟩
  simpa only [observe,promote48Log,List.cons_append,List.nil_append,src94,b95,BitVec.add_assoc] using run

def promoteLog (p : Buffers) :=
  promote0Log p ++ promote16Log p ++ promote32Log p ++ promote48Log p

theorem promoteRecord (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (pc : At a s 352) :
    ∃ t, Runs a (promoteLog a.b) s t ∧ Planned a h d id (promote a.b m) t ∧
      At a t 384 := by
  obtain ⟨v0,r0,q0,p0⟩ := promote0 e q pc
  obtain ⟨v16,r16,q16,p16⟩ := promote16 e q0 p0
  obtain ⟨v32,r32,q32,p32⟩ := promote32 e q16 p16
  obtain ⟨v48,r48,q48,p48⟩ := promote48 e q32 p32
  exact ⟨v48,(((r0.append r16).append r32).append r48),q48.plan,p48⟩

end Quic.FrameNewCid.ARM64
