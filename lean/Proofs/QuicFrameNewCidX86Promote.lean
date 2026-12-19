import Proofs.QuicFrameNewCidPromotion
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Destination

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

def promote0Log (p : Buffers) : List Event :=
  [⟨p.entry + 372, 7, [(.read, slotBase p + 160, 8)]⟩,
   ⟨p.entry + 379, 3, [(.write, slotBase p + 104, 8)]⟩]

theorem promote0 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p95 : At a s 372) :
    ∃ t, Runs a (promote0Log a.b) s t ∧ Destination a h d id (moveWord a.b m 0) 104 t ∧
      At a t 382 := by
  have c := q.plan.base
  have src95 : s.regs.rbx = slotBase a.b := q.plan.conn
  have input95_0 : LimitCell a.b.arena (slotBase a.b + 160) := e.geometry.slot_cell 160 (by decide) (by decide)
  have word95_0 : wordAt (bytes s.mem) (slotBase a.b + 160) = BitVec.ofNat 64 (slotWord a.b m 160) := by
    have eq := c.view.slot_read e.geometry 160 (by decide)
    exact eq
  have readPtr95_0 : s.regs.rbx + 160 = (slotBase a.b + 160) := by
    rw [src95]
    all_goals simp [BitVec.add_assoc]
  have got95_0 : s.mem.readSize .q (s.regs.rbx + 160) = BitVec.ofNat 64 (slotWord a.b m 160) := by
    rw [readPtr95_0]
    exact (read_word _ _ input95_0.fit).trans word95_0
  let u96 := op488b83a0000000 s
  have r95 := site95 e p95
  have p96 : At a u96 379 := by
    refine ⟨?_,p95.live,p95.frame⟩
    change s.rip + 7 = _
    rw [p95.pc,BitVec.add_assoc]
    rfl
  have c96 : Epilogue a m u96 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b96 : u96.regs.rdi = slotBase a.b + 104 := q.dst
  have cell96_0 : LimitCell a.b.arena (slotBase a.b + 104) := by
    exact e.geometry.slot_cell 104 (by decide) (by decide)
  have pos96_0 : u96.regs.rdi + 0 = (slotBase a.b + 104) := by
    rw [b96]
    all_goals simp [BitVec.add_assoc]
  have val96_0 : u96.regs.rax = BitVec.ofNat 64 (slotWord a.b m 160) := got95_0
  let mid96_0 := storeMem u96 (u96.regs.rdi + 0) (u96.regs.rax)
  have kept96_0 : Epilogue a (written (m) (slotBase a.b + 104) (BitVec.ofNat 64 (slotWord a.b m 160))) mid96_0 := by
    unfold mid96_0
    rw [pos96_0,val96_0]
    exact c96.store e (.inl cell96_0.hit) _
  let u97 := op488907 u96
  have r96 := site96 e p96
  have c97 : Epilogue a (written (m) (slotBase a.b + 104) (BitVec.ofNat 64 (slotWord a.b m 160))) u97 := ⟨kept96_0.frame,kept96_0.view,kept96_0.spill,kept96_0.live,kept96_0.ambient,kept96_0.r14,kept96_0.r15,kept96_0.sp⟩
  have p97 : At a u97 382 := by
    refine c97.atPC ?_
    change u96.rip + 3 = _
    rw [p96.pc,BitVec.add_assoc]
    rfl
  have run := r95.append (r96)
  refine ⟨u97,?_,⟨⟨c97,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p97⟩
  simpa [observe,promote0Log,List.cons_append,List.nil_append,p95.pc,p96.pc,src95,b96,Ea.addr,Ea.offset,Regs.get,Size.bytes,BitVec.add_assoc] using run

def promote8Log (p : Buffers) : List Event :=
  [⟨p.entry + 382, 7, [(.read, slotBase p + 168, 8)]⟩,
   ⟨p.entry + 389, 4, [(.write, slotBase p + 112, 8)]⟩]

theorem promote8 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p97 : At a s 382) :
    ∃ t, Runs a (promote8Log a.b) s t ∧ Destination a h d id (moveWord a.b m 8) 104 t ∧
      At a t 393 := by
  have c := q.plan.base
  have src97 : s.regs.rbx = slotBase a.b := q.plan.conn
  have input97_0 : LimitCell a.b.arena (slotBase a.b + 168) := e.geometry.slot_cell 168 (by decide) (by decide)
  have word97_0 : wordAt (bytes s.mem) (slotBase a.b + 168) = BitVec.ofNat 64 (slotWord a.b m 168) := by
    have eq := c.view.slot_read e.geometry 168 (by decide)
    exact eq
  have readPtr97_0 : s.regs.rbx + 168 = (slotBase a.b + 168) := by
    rw [src97]
    all_goals simp [BitVec.add_assoc]
  have got97_0 : s.mem.readSize .q (s.regs.rbx + 168) = BitVec.ofNat 64 (slotWord a.b m 168) := by
    rw [readPtr97_0]
    exact (read_word _ _ input97_0.fit).trans word97_0
  let u98 := op488b83a8000000 s
  have r97 := site97 e p97
  have p98 : At a u98 389 := by
    refine ⟨?_,p97.live,p97.frame⟩
    change s.rip + 7 = _
    rw [p97.pc,BitVec.add_assoc]
    rfl
  have c98 : Epilogue a m u98 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b98 : u98.regs.rdi = slotBase a.b + 104 := q.dst
  have cell98_0 : LimitCell a.b.arena (slotBase a.b + 112) := by
    exact e.geometry.slot_cell 112 (by decide) (by decide)
  have pos98_0 : u98.regs.rdi + 8 = (slotBase a.b + 112) := by
    rw [b98]
    all_goals simp [BitVec.add_assoc]
  have val98_0 : u98.regs.rax = BitVec.ofNat 64 (slotWord a.b m 168) := got97_0
  let mid98_0 := storeMem u98 (u98.regs.rdi + 8) (u98.regs.rax)
  have kept98_0 : Epilogue a (written (m) (slotBase a.b + 112) (BitVec.ofNat 64 (slotWord a.b m 168))) mid98_0 := by
    unfold mid98_0
    rw [pos98_0,val98_0]
    exact c98.store e (.inl cell98_0.hit) _
  let u99 := op48894708 u98
  have r98 := site98 e p98
  have c99 : Epilogue a (written (m) (slotBase a.b + 112) (BitVec.ofNat 64 (slotWord a.b m 168))) u99 := ⟨kept98_0.frame,kept98_0.view,kept98_0.spill,kept98_0.live,kept98_0.ambient,kept98_0.r14,kept98_0.r15,kept98_0.sp⟩
  have p99 : At a u99 393 := by
    refine c99.atPC ?_
    change u98.rip + 4 = _
    rw [p98.pc,BitVec.add_assoc]
    rfl
  have run := r97.append (r98)
  refine ⟨u99,?_,⟨⟨c99,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p99⟩
  simpa [observe,promote8Log,List.cons_append,List.nil_append,p97.pc,p98.pc,src97,b98,Ea.addr,Ea.offset,Regs.get,Size.bytes,BitVec.add_assoc] using run

def promote16Log (p : Buffers) : List Event :=
  [⟨p.entry + 393, 7, [(.read, slotBase p + 176, 8)]⟩,
   ⟨p.entry + 400, 4, [(.write, slotBase p + 120, 8)]⟩]

theorem promote16 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p99 : At a s 393) :
    ∃ t, Runs a (promote16Log a.b) s t ∧ Destination a h d id (moveWord a.b m 16) 104 t ∧
      At a t 404 := by
  have c := q.plan.base
  have src99 : s.regs.rbx = slotBase a.b := q.plan.conn
  have input99_0 : LimitCell a.b.arena (slotBase a.b + 176) := e.geometry.slot_cell 176 (by decide) (by decide)
  have word99_0 : wordAt (bytes s.mem) (slotBase a.b + 176) = BitVec.ofNat 64 (slotWord a.b m 176) := by
    have eq := c.view.slot_read e.geometry 176 (by decide)
    exact eq
  have readPtr99_0 : s.regs.rbx + 176 = (slotBase a.b + 176) := by
    rw [src99]
    all_goals simp [BitVec.add_assoc]
  have got99_0 : s.mem.readSize .q (s.regs.rbx + 176) = BitVec.ofNat 64 (slotWord a.b m 176) := by
    rw [readPtr99_0]
    exact (read_word _ _ input99_0.fit).trans word99_0
  let u100 := op488b83b0000000 s
  have r99 := site99 e p99
  have p100 : At a u100 400 := by
    refine ⟨?_,p99.live,p99.frame⟩
    change s.rip + 7 = _
    rw [p99.pc,BitVec.add_assoc]
    rfl
  have c100 : Epilogue a m u100 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b100 : u100.regs.rdi = slotBase a.b + 104 := q.dst
  have cell100_0 : LimitCell a.b.arena (slotBase a.b + 120) := by
    exact e.geometry.slot_cell 120 (by decide) (by decide)
  have pos100_0 : u100.regs.rdi + 16 = (slotBase a.b + 120) := by
    rw [b100]
    all_goals simp [BitVec.add_assoc]
  have val100_0 : u100.regs.rax = BitVec.ofNat 64 (slotWord a.b m 176) := got99_0
  let mid100_0 := storeMem u100 (u100.regs.rdi + 16) (u100.regs.rax)
  have kept100_0 : Epilogue a (written (m) (slotBase a.b + 120) (BitVec.ofNat 64 (slotWord a.b m 176))) mid100_0 := by
    unfold mid100_0
    rw [pos100_0,val100_0]
    exact c100.store e (.inl cell100_0.hit) _
  let u101 := op48894710 u100
  have r100 := site100 e p100
  have c101 : Epilogue a (written (m) (slotBase a.b + 120) (BitVec.ofNat 64 (slotWord a.b m 176))) u101 := ⟨kept100_0.frame,kept100_0.view,kept100_0.spill,kept100_0.live,kept100_0.ambient,kept100_0.r14,kept100_0.r15,kept100_0.sp⟩
  have p101 : At a u101 404 := by
    refine c101.atPC ?_
    change u100.rip + 4 = _
    rw [p100.pc,BitVec.add_assoc]
    rfl
  have run := r99.append (r100)
  refine ⟨u101,?_,⟨⟨c101,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p101⟩
  simpa [observe,promote16Log,List.cons_append,List.nil_append,p99.pc,p100.pc,src99,b100,Ea.addr,Ea.offset,Regs.get,Size.bytes,BitVec.add_assoc] using run

def promote24Log (p : Buffers) : List Event :=
  [⟨p.entry + 404, 7, [(.read, slotBase p + 184, 8)]⟩,
   ⟨p.entry + 411, 4, [(.write, slotBase p + 128, 8)]⟩]

theorem promote24 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p101 : At a s 404) :
    ∃ t, Runs a (promote24Log a.b) s t ∧ Destination a h d id (moveWord a.b m 24) 104 t ∧
      At a t 415 := by
  have c := q.plan.base
  have src101 : s.regs.rbx = slotBase a.b := q.plan.conn
  have input101_0 : LimitCell a.b.arena (slotBase a.b + 184) := e.geometry.slot_cell 184 (by decide) (by decide)
  have word101_0 : wordAt (bytes s.mem) (slotBase a.b + 184) = BitVec.ofNat 64 (slotWord a.b m 184) := by
    have eq := c.view.slot_read e.geometry 184 (by decide)
    exact eq
  have readPtr101_0 : s.regs.rbx + 184 = (slotBase a.b + 184) := by
    rw [src101]
    all_goals simp [BitVec.add_assoc]
  have got101_0 : s.mem.readSize .q (s.regs.rbx + 184) = BitVec.ofNat 64 (slotWord a.b m 184) := by
    rw [readPtr101_0]
    exact (read_word _ _ input101_0.fit).trans word101_0
  let u102 := op488b83b8000000 s
  have r101 := site101 e p101
  have p102 : At a u102 411 := by
    refine ⟨?_,p101.live,p101.frame⟩
    change s.rip + 7 = _
    rw [p101.pc,BitVec.add_assoc]
    rfl
  have c102 : Epilogue a m u102 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b102 : u102.regs.rdi = slotBase a.b + 104 := q.dst
  have cell102_0 : LimitCell a.b.arena (slotBase a.b + 128) := by
    exact e.geometry.slot_cell 128 (by decide) (by decide)
  have pos102_0 : u102.regs.rdi + 24 = (slotBase a.b + 128) := by
    rw [b102]
    all_goals simp [BitVec.add_assoc]
  have val102_0 : u102.regs.rax = BitVec.ofNat 64 (slotWord a.b m 184) := got101_0
  let mid102_0 := storeMem u102 (u102.regs.rdi + 24) (u102.regs.rax)
  have kept102_0 : Epilogue a (written (m) (slotBase a.b + 128) (BitVec.ofNat 64 (slotWord a.b m 184))) mid102_0 := by
    unfold mid102_0
    rw [pos102_0,val102_0]
    exact c102.store e (.inl cell102_0.hit) _
  let u103 := op48894718 u102
  have r102 := site102 e p102
  have c103 : Epilogue a (written (m) (slotBase a.b + 128) (BitVec.ofNat 64 (slotWord a.b m 184))) u103 := ⟨kept102_0.frame,kept102_0.view,kept102_0.spill,kept102_0.live,kept102_0.ambient,kept102_0.r14,kept102_0.r15,kept102_0.sp⟩
  have p103 : At a u103 415 := by
    refine c103.atPC ?_
    change u102.rip + 4 = _
    rw [p102.pc,BitVec.add_assoc]
    rfl
  have run := r101.append (r102)
  refine ⟨u103,?_,⟨⟨c103,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p103⟩
  simpa [observe,promote24Log,List.cons_append,List.nil_append,p101.pc,p102.pc,src101,b102,Ea.addr,Ea.offset,Regs.get,Size.bytes,BitVec.add_assoc] using run

def promote32Log (p : Buffers) : List Event :=
  [⟨p.entry + 415, 7, [(.read, slotBase p + 192, 8)]⟩,
   ⟨p.entry + 422, 4, [(.write, slotBase p + 136, 8)]⟩]

theorem promote32 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p103 : At a s 415) :
    ∃ t, Runs a (promote32Log a.b) s t ∧ Destination a h d id (moveWord a.b m 32) 104 t ∧
      At a t 426 := by
  have c := q.plan.base
  have src103 : s.regs.rbx = slotBase a.b := q.plan.conn
  have input103_0 : LimitCell a.b.arena (slotBase a.b + 192) := e.geometry.slot_cell 192 (by decide) (by decide)
  have word103_0 : wordAt (bytes s.mem) (slotBase a.b + 192) = BitVec.ofNat 64 (slotWord a.b m 192) := by
    have eq := c.view.slot_read e.geometry 192 (by decide)
    exact eq
  have readPtr103_0 : s.regs.rbx + 192 = (slotBase a.b + 192) := by
    rw [src103]
    all_goals simp [BitVec.add_assoc]
  have got103_0 : s.mem.readSize .q (s.regs.rbx + 192) = BitVec.ofNat 64 (slotWord a.b m 192) := by
    rw [readPtr103_0]
    exact (read_word _ _ input103_0.fit).trans word103_0
  let u104 := op488b83c0000000 s
  have r103 := site103 e p103
  have p104 : At a u104 422 := by
    refine ⟨?_,p103.live,p103.frame⟩
    change s.rip + 7 = _
    rw [p103.pc,BitVec.add_assoc]
    rfl
  have c104 : Epilogue a m u104 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b104 : u104.regs.rdi = slotBase a.b + 104 := q.dst
  have cell104_0 : LimitCell a.b.arena (slotBase a.b + 136) := by
    exact e.geometry.slot_cell 136 (by decide) (by decide)
  have pos104_0 : u104.regs.rdi + 32 = (slotBase a.b + 136) := by
    rw [b104]
    all_goals simp [BitVec.add_assoc]
  have val104_0 : u104.regs.rax = BitVec.ofNat 64 (slotWord a.b m 192) := got103_0
  let mid104_0 := storeMem u104 (u104.regs.rdi + 32) (u104.regs.rax)
  have kept104_0 : Epilogue a (written (m) (slotBase a.b + 136) (BitVec.ofNat 64 (slotWord a.b m 192))) mid104_0 := by
    unfold mid104_0
    rw [pos104_0,val104_0]
    exact c104.store e (.inl cell104_0.hit) _
  let u105 := op48894720 u104
  have r104 := site104 e p104
  have c105 : Epilogue a (written (m) (slotBase a.b + 136) (BitVec.ofNat 64 (slotWord a.b m 192))) u105 := ⟨kept104_0.frame,kept104_0.view,kept104_0.spill,kept104_0.live,kept104_0.ambient,kept104_0.r14,kept104_0.r15,kept104_0.sp⟩
  have p105 : At a u105 426 := by
    refine c105.atPC ?_
    change u104.rip + 4 = _
    rw [p104.pc,BitVec.add_assoc]
    rfl
  have run := r103.append (r104)
  refine ⟨u105,?_,⟨⟨c105,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p105⟩
  simpa [observe,promote32Log,List.cons_append,List.nil_append,p103.pc,p104.pc,src103,b104,Ea.addr,Ea.offset,Regs.get,Size.bytes,BitVec.add_assoc] using run

def promote40Log (p : Buffers) : List Event :=
  [⟨p.entry + 426, 7, [(.read, slotBase p + 200, 8)]⟩,
   ⟨p.entry + 433, 4, [(.write, slotBase p + 144, 8)]⟩]

theorem promote40 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p105 : At a s 426) :
    ∃ t, Runs a (promote40Log a.b) s t ∧ Destination a h d id (moveWord a.b m 40) 104 t ∧
      At a t 437 := by
  have c := q.plan.base
  have src105 : s.regs.rbx = slotBase a.b := q.plan.conn
  have input105_0 : LimitCell a.b.arena (slotBase a.b + 200) := e.geometry.slot_cell 200 (by decide) (by decide)
  have word105_0 : wordAt (bytes s.mem) (slotBase a.b + 200) = BitVec.ofNat 64 (slotWord a.b m 200) := by
    have eq := c.view.slot_read e.geometry 200 (by decide)
    exact eq
  have readPtr105_0 : s.regs.rbx + 200 = (slotBase a.b + 200) := by
    rw [src105]
    all_goals simp [BitVec.add_assoc]
  have got105_0 : s.mem.readSize .q (s.regs.rbx + 200) = BitVec.ofNat 64 (slotWord a.b m 200) := by
    rw [readPtr105_0]
    exact (read_word _ _ input105_0.fit).trans word105_0
  let u106 := op488b83c8000000 s
  have r105 := site105 e p105
  have p106 : At a u106 433 := by
    refine ⟨?_,p105.live,p105.frame⟩
    change s.rip + 7 = _
    rw [p105.pc,BitVec.add_assoc]
    rfl
  have c106 : Epilogue a m u106 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b106 : u106.regs.rdi = slotBase a.b + 104 := q.dst
  have cell106_0 : LimitCell a.b.arena (slotBase a.b + 144) := by
    exact e.geometry.slot_cell 144 (by decide) (by decide)
  have pos106_0 : u106.regs.rdi + 40 = (slotBase a.b + 144) := by
    rw [b106]
    all_goals simp [BitVec.add_assoc]
  have val106_0 : u106.regs.rax = BitVec.ofNat 64 (slotWord a.b m 200) := got105_0
  let mid106_0 := storeMem u106 (u106.regs.rdi + 40) (u106.regs.rax)
  have kept106_0 : Epilogue a (written (m) (slotBase a.b + 144) (BitVec.ofNat 64 (slotWord a.b m 200))) mid106_0 := by
    unfold mid106_0
    rw [pos106_0,val106_0]
    exact c106.store e (.inl cell106_0.hit) _
  let u107 := op48894728 u106
  have r106 := site106 e p106
  have c107 : Epilogue a (written (m) (slotBase a.b + 144) (BitVec.ofNat 64 (slotWord a.b m 200))) u107 := ⟨kept106_0.frame,kept106_0.view,kept106_0.spill,kept106_0.live,kept106_0.ambient,kept106_0.r14,kept106_0.r15,kept106_0.sp⟩
  have p107 : At a u107 437 := by
    refine c107.atPC ?_
    change u106.rip + 4 = _
    rw [p106.pc,BitVec.add_assoc]
    rfl
  have run := r105.append (r106)
  refine ⟨u107,?_,⟨⟨c107,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p107⟩
  simpa [observe,promote40Log,List.cons_append,List.nil_append,p105.pc,p106.pc,src105,b106,Ea.addr,Ea.offset,Regs.get,Size.bytes,BitVec.add_assoc] using run

def promote48Log (p : Buffers) : List Event :=
  [⟨p.entry + 437, 7, [(.read, slotBase p + 208, 8)]⟩,
   ⟨p.entry + 444, 4, [(.write, slotBase p + 152, 8)]⟩]

theorem promote48 (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (p107 : At a s 437) :
    ∃ t, Runs a (promote48Log a.b) s t ∧ Destination a h d id (moveWord a.b m 48) 104 t ∧
      At a t 448 := by
  have c := q.plan.base
  have src107 : s.regs.rbx = slotBase a.b := q.plan.conn
  have input107_0 : LimitCell a.b.arena (slotBase a.b + 208) := e.geometry.slot_cell 208 (by decide) (by decide)
  have word107_0 : wordAt (bytes s.mem) (slotBase a.b + 208) = BitVec.ofNat 64 (slotWord a.b m 208) := by
    have eq := c.view.slot_read e.geometry 208 (by decide)
    exact eq
  have readPtr107_0 : s.regs.rbx + 208 = (slotBase a.b + 208) := by
    rw [src107]
    all_goals simp [BitVec.add_assoc]
  have got107_0 : s.mem.readSize .q (s.regs.rbx + 208) = BitVec.ofNat 64 (slotWord a.b m 208) := by
    rw [readPtr107_0]
    exact (read_word _ _ input107_0.fit).trans word107_0
  let u108 := op488b83d0000000 s
  have r107 := site107 e p107
  have p108 : At a u108 444 := by
    refine ⟨?_,p107.live,p107.frame⟩
    change s.rip + 7 = _
    rw [p107.pc,BitVec.add_assoc]
    rfl
  have c108 : Epilogue a m u108 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b108 : u108.regs.rdi = slotBase a.b + 104 := q.dst
  have cell108_0 : LimitCell a.b.arena (slotBase a.b + 152) := by
    exact e.geometry.slot_cell 152 (by decide) (by decide)
  have pos108_0 : u108.regs.rdi + 48 = (slotBase a.b + 152) := by
    rw [b108]
    all_goals simp [BitVec.add_assoc]
  have val108_0 : u108.regs.rax = BitVec.ofNat 64 (slotWord a.b m 208) := got107_0
  let mid108_0 := storeMem u108 (u108.regs.rdi + 48) (u108.regs.rax)
  have kept108_0 : Epilogue a (written (m) (slotBase a.b + 152) (BitVec.ofNat 64 (slotWord a.b m 208))) mid108_0 := by
    unfold mid108_0
    rw [pos108_0,val108_0]
    exact c108.store e (.inl cell108_0.hit) _
  let u109 := op48894730 u108
  have r108 := site108 e p108
  have c109 : Epilogue a (written (m) (slotBase a.b + 152) (BitVec.ofNat 64 (slotWord a.b m 208))) u109 := ⟨kept108_0.frame,kept108_0.view,kept108_0.spill,kept108_0.live,kept108_0.ambient,kept108_0.r14,kept108_0.r15,kept108_0.sp⟩
  have p109 : At a u109 448 := by
    refine c109.atPC ?_
    change u108.rip + 4 = _
    rw [p108.pc,BitVec.add_assoc]
    rfl
  have run := r107.append (r108)
  refine ⟨u109,?_,⟨⟨c109,q.plan.conn,q.plan.src,q.plan.output,q.plan.next,q.plan.seq,q.plan.prior,q.plan.len,q.plan.queued,q.plan.live,q.plan.spare⟩,q.dst⟩,p109⟩
  simpa [observe,promote48Log,List.cons_append,List.nil_append,p107.pc,p108.pc,src107,b108,Ea.addr,Ea.offset,Regs.get,Size.bytes,BitVec.add_assoc] using run

def promoteLog (p : Buffers) :=
  promote0Log p ++ promote8Log p ++ promote16Log p ++ promote24Log p ++ promote32Log p ++ promote40Log p ++ promote48Log p

theorem promoteRecord (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Destination a h d id m 104 s) (pc : At a s 372) :
    ∃ t, Runs a (promoteLog a.b) s t ∧ Planned a h d id (promote a.b m) t ∧
      At a t 448 := by
  obtain ⟨v0,r0,q0,p0⟩ := promote0 e q pc
  obtain ⟨v8,r8,q8,p8⟩ := promote8 e q0 p0
  obtain ⟨v16,r16,q16,p16⟩ := promote16 e q8 p8
  obtain ⟨v24,r24,q24,p24⟩ := promote24 e q16 p16
  obtain ⟨v32,r32,q32,p32⟩ := promote32 e q24 p24
  obtain ⟨v40,r40,q40,p40⟩ := promote40 e q32 p32
  obtain ⟨v48,r48,q48,p48⟩ := promote48 e q40 p40
  exact ⟨v48,((((((r0.append r8).append r16).append r24).append r32).append r40).append r48),q48.plan,p48⟩

end Quic.FrameNewCid.X86_64
