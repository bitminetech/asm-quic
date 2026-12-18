import Proofs.QuicRecordSentX86StampSlot

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 1250000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def packFlagsLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 90, 4, [(.read,p.request + 24,8)]⟩,
   ⟨p.entry + 94, 4, [(.read,p.request + 32,8)]⟩,
   ⟨p.entry + 98, 3, []⟩,
   ⟨p.entry + 101, 4, []⟩,
   ⟨p.entry + 105, 3, []⟩,
   ⟨p.entry + 108, 4, []⟩]

theorem packFlags (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.stamped) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 90)
    (ptr : s.regs.rax = a.b.slot a.x) :
    ∃ t, Runs a (packFlagsLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.stamped) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 112 ∧
      t.regs.rax = a.b.slot a.x ∧ t.regs.r13 = BitVec.ofNat 64 a.x.flags ∧ t.regs.rdx = BitVec.ofNat 64 a.x.count ∧
      t.regs.rcx = (BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1 := by
  have g := e.geometry
  have f22 := g.requestWord (d := 24) (by decide) (by decide)
  have fit22 : (a.b.request + 24).toNat + 8 ≤ 2^64 := subvalid g.event f22.hit
  have read22 : wordAt (bytes s.mem) (a.b.request + 24) = BitVec.ofNat 64 a.x.flags :=
    e.input.requestRead g c.view (d := 24) (by decide) (by decide)
  have v22 : s.mem.readSize .q (s.regs.rbp+24) = BitVec.ofNat 64 a.x.flags := by
    rw [c.request,read_word _ _ fit22,read22]
  have f23 := g.requestWord (d := 32) (by decide) (by decide)
  have fit23 : (a.b.request + 32).toNat + 8 ≤ 2^64 := subvalid g.event f23.hit
  have read23 : wordAt (bytes s.mem) (a.b.request + 32) = BitVec.ofNat 64 a.x.count :=
    e.input.requestRead g c.view (d := 32) (by decide) (by decide)
  have v23 : s.mem.readSize .q (s.regs.rbp+32) = BitVec.ofNat 64 a.x.count := by
    rw [c.request,read_word _ _ fit23,read23]
  have p22 := c.atPC (off := 90) pc
  let u23 := op4c8b6d18 s
  have r22 := site22 e p22
  have p23 : At a u23 94 := by
    refine ⟨?_,p22.live,p22.frame⟩
    change s.rip + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  let u24 := op488b5520 u23
  have r23 := site23 e p23
  have p24 : At a u24 98 := by
    refine ⟨?_,p23.live,p23.frame⟩
    change u23.rip + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  let u25 := op4889d1 u24
  have r24 := site24 e p24
  have p25 : At a u25 101 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.rip + 3 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := op48c1e108 u25
  have r25 := site25 e p25
  have p26 : At a u26 105 := by
    refine ⟨?_,p25.live,p25.frame⟩
    change u25.rip + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  let u27 := op4c01e9 u26
  have r26 := site26 e p26
  have p27 : At a u27 108 := by
    refine ⟨?_,p26.live,p26.frame⟩
    change u26.rip + 3 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op4883c101 u27
  have r27 := site27 e p27
  have p28 : At a u28 112 := by
    refine ⟨?_,p27.live,p27.frame⟩
    change u27.rip + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have value : u28.regs.rcx = (BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1 := by
    change (s.mem.readSize .q (s.regs.rbp + 32) * BitVec.twoPow 64 8) + s.mem.readSize .q (s.regs.rbp + 24) + 1 = _
    rw [v23,v22,BitVec.shiftLeft_eq_mul_twoPow]
  have req23 : u23.regs.rbp = a.b.request := c.request
  refine ⟨u28,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p28.pc,ptr,v22,v23,value⟩
  have run := (((((r22.append r23).append r24).append r25).append r26).append r27)
  simp only [observe,p22.pc,p23.pc,p24.pc,p25.pc,p26.pc,p27.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.request,req23,List.cons_append,List.nil_append] at run
  exact run

def packSpaceLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, [(.read,p.request + 16,8)]⟩]

theorem packSpace (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.stamped) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 112)
    (ptr : s.regs.rax = a.b.slot a.x)
    (flag : s.regs.r13 = BitVec.ofNat 64 a.x.flags) (count : s.regs.rdx = BitVec.ofNat 64 a.x.count)
    (upper : s.regs.rcx = (BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) :
    ∃ t, Runs a (packSpaceLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.stamped) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 120 ∧
      t.regs.rax = a.b.slot a.x ∧ t.regs.r13 = BitVec.ofNat 64 a.x.flags ∧ t.regs.rdx = BitVec.ofNat 64 a.x.count ∧
      t.regs.rcx = (((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space := by
  have g := e.geometry
  have f29 := g.requestWord (d := 16) (by decide) (by decide)
  have fit29 : (a.b.request + 16).toNat + 8 ≤ 2^64 := subvalid g.event f29.hit
  have read29 : wordAt (bytes s.mem) (a.b.request + 16) = BitVec.ofNat 64 a.x.space :=
    e.input.requestRead g c.view (d := 16) (by decide) (by decide)
  have v29 : s.mem.readSize .q (s.regs.rbp+16) = BitVec.ofNat 64 a.x.space := by
    rw [c.request,read_word _ _ fit29,read29]
  have p28 := c.atPC (off := 112) pc
  let u29 := op48c1e108 s
  have r28 := site28 e p28
  have p29 : At a u29 116 := by
    refine ⟨?_,p28.live,p28.frame⟩
    change s.rip + 4 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  let u30 := op48034d10 u29
  have r29 := site29 e p29
  have p30 : At a u30 120 := by
    refine ⟨?_,p29.live,p29.frame⟩
    change u29.rip + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have value : u30.regs.rcx = (((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space := by
    change (s.regs.rcx * BitVec.twoPow 64 8) + s.mem.readSize .q (s.regs.rbp + 16) = _
    rw [upper,v29]
    simp only [BitVec.shiftLeft_eq_mul_twoPow]
  have req29 : u29.regs.rbp = a.b.request := c.request
  refine ⟨u30,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p30.pc,ptr,flag,count,value⟩
  have run := (r28.append r29)
  simp only [observe,p28.pc,p29.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,req29,List.cons_append,List.nil_append] at run
  exact run

def packSizeLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, [(.read,p.request + 40,8)]⟩,
   ⟨p.entry + 128, 4, [(.write,p.slot x + 16,8)]⟩]

theorem packShift (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.stamped) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 120)
    (ptr : s.regs.rax = a.b.slot a.x)
    (flag : s.regs.r13 = BitVec.ofNat 64 a.x.flags) (count : s.regs.rdx = BitVec.ofNat 64 a.x.count)
    (upper : s.regs.rcx = (((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space) :
    ∃ t, Runs a ([⟨a.b.entry + 120,4,[]⟩]) s t ∧ Control a (placed a.b (original a) a.x.stamped) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 124 ∧
      t.regs.rax = a.b.slot a.x ∧ t.regs.r13 = BitVec.ofNat 64 a.x.flags ∧ t.regs.rdx = BitVec.ofNat 64 a.x.count ∧
      t.regs.rcx = ((((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space) <<< 16 := by
  have p := c.atPC (off := 120) pc
  let t := op48c1e110 s
  have run := site30 e p
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,
    ?_,ptr,flag,count,?_⟩
  · simp only [observe,pc] at run
    exact run
  · change s.rip + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  · change s.regs.rcx * BitVec.twoPow 64 16 = _
    rw [upper]
    simp only [BitVec.shiftLeft_eq_mul_twoPow]

theorem packSize (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.stamped) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 124)
    (ptr : s.regs.rax = a.b.slot a.x)
    (flag : s.regs.r13 = BitVec.ofNat 64 a.x.flags) (count : s.regs.rdx = BitVec.ofNat 64 a.x.count)
    (upper : s.regs.rcx = ((((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space) <<< 16) :
    ∃ t, Runs a ((packSizeLog a.b a.x).tail) s t ∧ Control a (placed a.b (original a) a.x.header) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 132 ∧
      t.regs.rax = a.b.slot a.x ∧ t.regs.r13 = BitVec.ofNat 64 a.x.flags ∧ t.regs.rdx = BitVec.ofNat 64 a.x.count := by
  have g := e.geometry
  have field := e.input.slotField g (d := 16) (by decide) (by decide)
  have small : a.x.info < 2^64 := Nat.lt_trans e.input.valid.infoFits (by decide)
  have f31 := g.requestWord (d := 40) (by decide) (by decide)
  have fit31 : (a.b.request + 40).toNat + 8 ≤ 2^64 := subvalid g.event f31.hit
  have read31 : wordAt (bytes s.mem) (a.b.request + 40) = BitVec.ofNat 64 a.x.size :=
    e.input.requestRead g c.view (d := 40) (by decide) (by decide)
  have v31 : s.mem.readSize .q (s.regs.rbp+40) = BitVec.ofNat 64 a.x.size := by
    rw [c.request,read_word _ _ fit31,read31]
  have p31 := c.atPC (off := 124) pc
  let u32 := op48034d28 s
  have r31 := site31 e p31
  have p32 : At a u32 128 := by
    refine ⟨?_,p31.live,p31.frame⟩
    change s.rip + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  let u33 := op48894810 u32
  have r32 := site32 e p32
  have value : u32.regs.rcx = BitVec.ofNat 64 a.x.info := by
    change s.regs.rcx + s.mem.readSize .q (s.regs.rbp + 40) = _
    rw [upper,v31]
    exact packedWordRev _
  have store : u33.mem = s.mem.writeSize .q (a.b.slot a.x + 16) (BitVec.ofNat 64 (a.x.info)) := by
    change s.mem.writeSize .q (s.regs.rax + 16) (u32.regs.rcx) = _
    rw [value,ptr]
  have frame := Framed.word e c.frame (.inl field.hit) store
  have mem := (congrArg bytes store).trans (store8_bytes _ _ _ (field.fit g))
  obtain ⟨view,spill⟩ := stateWrite (t := u33) e c field (small) mem
  have p33 : At a u33 132 := by
    refine ⟨?_,c.live,frame⟩
    change u32.rip + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have writePtr : u32.regs.rax = a.b.slot a.x := ptr
  have req31 : s.regs.rbp = a.b.request := c.request
  refine ⟨u33,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.request,c.conn⟩,p33.pc,ptr,flag,count⟩
  have run := (r31.append r32)
  simp only [observe,p31.pc,p32.pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,req31,writePtr,List.cons_append,List.nil_append] at run
  exact run

def packSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 90, 4, [(.read,p.request + 24,8)]⟩,
   ⟨p.entry + 94, 4, [(.read,p.request + 32,8)]⟩,
   ⟨p.entry + 98, 3, []⟩,
   ⟨p.entry + 101, 4, []⟩,
   ⟨p.entry + 105, 3, []⟩,
   ⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, [(.read,p.request + 40,8)]⟩,
   ⟨p.entry + 128, 4, [(.write,p.slot x + 16,8)]⟩]

theorem packSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.stamped) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 90)
    (ptr : s.regs.rax = a.b.slot a.x) :
    ∃ t, Runs a (packSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.header) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 132 ∧
      t.regs.rax = a.b.slot a.x ∧
      t.regs.r13 = BitVec.ofNat 64 a.x.flags ∧ t.regs.rdx = BitVec.ofNat 64 a.x.count := by
  obtain ⟨u,left,cu,pu,ptr,flag,n,f⟩ := packFlags e c pc ptr
  obtain ⟨v,mid,cv,pv,ptr,flag,n,b⟩ := packSpace e cu pu ptr flag n f
  obtain ⟨w,sh,cw,pw,ptr,flag,n,d⟩ := packShift e cv pv ptr flag n b
  obtain ⟨t,right,ct,pt,ptr,flag,n⟩ := packSize e cw pw ptr flag n d
  exact ⟨t,(left.append mid).append (sh.append right),ct,pt,ptr,flag,n⟩

end Quic.RecordSent.X86_64
