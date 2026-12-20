import Proofs.QuicOnClientHelloX86KeySelectSites

namespace Quic.OnClientHello.X86_64.Inner
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

variable {payload : Wire} {tag off : Nat}

def saveFirstLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2053,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+2058,5,[(.write,cell p b 24,8)]⟩,
   ⟨b.entry+2063,4,[(.read,cell p b 0,1),(.write,cell p b 0,1)]⟩,
   ⟨b.entry+2067,2,[]⟩]

theorem saveFirstScope (e : Loaded l a) : Scoped os.profile a.b (saveFirstLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 96 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 2053) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 8,8)) (w _ (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2058) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 24,8)) (w _ (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2063) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 1 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact (show writes os.profile a.b (cell os.profile a.b 0) 1 from
        .inr (.inl (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))
  refine Scoped.cons (g.observed (d := 2067) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveFirst (e : Loaded l a) (c : Children Cpu)
    (h : GroupAt a s 2053 cur last payload xs ys q mark tag)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) :
    ∃ t, Route engine os.profile a.b c ((saveFirstLog os.profile a.b).map Observation.step) s t ∧
      KeyAt a t 2103 cur last payload xs ys (selectKey q tag off payload.length) mark := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2053 := f.pc
  have geo := e.geometry
  have room : 96 ≤ frame os.profile := by cases os <;> decide
  have can (d : Nat) (fit : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 :=
    .inr (.inl (geo.frameWord (off := d) (by omega) (by decide)))
  let u1 := inst2053 s
  have r0 := at_inst2053 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 2058 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr0 : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [f.sp];rfl
  obtain ⟨fr1,store1⟩ := store_at (s := s) (t := u1) (w := cur)
    e f.frame (can 8 (by decide))
    (by rw [← addr0,← data.start];rfl)
  let u2 := inst2058 u1
  have r1 := at_inst2058 (s := u1) e fr1 f.live p1
  have p2 : u2.rip = a.b.entry + 2063 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have addr1 : s.regs.rsp+24 = cell os.profile a.b 24 := by rw [f.sp];rfl
  obtain ⟨fr2,store2⟩ := store_at (s := u1) (t := u2) (w := BitVec.ofNat 64 tag)
    e fr1 (can 24 (by decide))
    (by rw [← addr1,← h.code];rfl)
  let u3 := inst2063 u2
  have r2 := at_inst2063 (s := u2) e fr2 f.live p2
  have p3 : u3.rip = a.b.entry + 2067 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have addr2 : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have one := Edit.word (i := 8) geo (by omega) store1
  have two := Edit.word (i := 24) geo (by omega) store2
  have pair : Edit os.profile a.b (bytes s.mem) (bytes u2.mem) 8 32 :=
    one.thenEdit two (by decide) (by decide)
  have old : wordAt (bytes u2.mem) (cell os.profile a.b 0) = indicators q := by
    rw [pair.atWord geo (by omega) (by decide),g.flags]
  have value : ((u2.mem.readSize .b u2.regs.rsp ||| 128) &&& 255) = indicators (selectKey q tag off payload.length) := by
    have pos : u2.regs.rsp = cell os.profile a.b 0 := addr2
    have full : u2.mem.readSize .q u2.regs.rsp = indicators q := by
      rw [pos,read_word _ _ (geo.frameFit (d := 0) (by omega)),old]
    have low : (u2.mem.readSize .q u2.regs.rsp).setWidth 8 = u2.mem.read u2.regs.rsp := by
      change (u2.mem.readN u2.regs.rsp 8).setWidth 8 = _
      rw [Mem.readN]
      simp
    have byte : u2.mem.readSize .b u2.regs.rsp = (u2.mem.read u2.regs.rsp).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,Size.bytes]
    rw [byte,← low,full,lowFlags,← selectedFlags q tag off payload.length,maskByte]
  have ok : Writable os.profile a.b (cell os.profile a.b 0) := by
    have fit : inside (a.b.scratch os.profile) (cell os.profile a.b 0) 1 :=
      geo.frameWord (by omega) (by decide)
    refine .inr (.inl ?_)
    unfold inside at fit
    unfold Region.Contains
    omega
  obtain ⟨fr3,store3⟩ := storeOctet (s := u2) (t := u3)
    (x := UInt8.ofBitVec ((indicators (selectKey q tag off payload.length)).setWidth 8)) fr2 ok
    (by rw [← addr2,← value];rfl)
  have flagEdit := Edit.byte (i := 0) geo (by omega) store3
  have flags := writeFlagByte (geo.frameFit (d := 0) (by omega)) old store3
  let u4 := inst2067 u3
  have r3 := at_inst2067 (s := u3) e fr3 f.live p3
  have path : Path engine os.profile a.b (saveFirstLog os.profile a.b) s u4 := by
    unfold saveFirstLog
    rw [← addr0,← addr1,← addr2]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,p2,p3] using
      r0.append (r1.append (r2.append r3))
  have run := Route.block (c := c) path (saveFirstScope e)
  have target : u3.rip+2+34 = a.b.entry+2103 := by
    rw [p3];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+2103) = true :=
    (e.executable _ (geo.site (d := 2103) (by rw [size os];decide))).2
  unfold u4 inst2067 at run
  rw [target,Cpu.setRipChecked,if_pos canon] at run
  have change : Edit os.profile a.b (bytes s.mem) (bytes u3.mem) 0 32 :=
    pair.thenEdit flagEdit (by decide) (by decide)
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u3.mem) :=
    fun v ok _ => change.outside geo (by omega) v ok
  have key : wordAt (bytes u3.mem) (cell os.profile a.b 8) = cur := by
    rw [flagEdit.atWord geo (by omega) (by decide),two.atWord geo (by omega) (by decide),
      store1,Quic.StreamFree.Registered.wordWritten]
  have group : wordAt (bytes u3.mem) (cell os.profile a.b 24) = BitVec.ofNat 64 tag := by
    rw [flagEdit.atWord geo (by omega) (by decide),store2,Quic.StreamFree.Registered.wordWritten]
  have saved : wordAt (bytes u3.mem) (cell os.profile a.b 16) = last := by
    rw [flagEdit.atWord geo (by omega) (by decide),two.atWord geo (by omega) (by decide),
      one.atWord geo (by omega) (by decide),data.endPtr]
  have params : ∀ xs, q.params = some xs →
      wordAt (bytes u3.mem) (cell os.profile a.b 80) = mark ∧
      wordAt (bytes u3.mem) (cell os.profile a.b 88) = endOf mark xs := by
    intro xs eq
    rw [change.atWord geo (k := 80) (by omega) (by decide),change.atWord geo (k := 88) (by omega) (by decide)]
    exact g.params _ eq
  exact ⟨_,run,⟨⟨fr3,f.live,rfl,f.sp,f.ambient,keptLocal geo change (by decide) f.bank⟩,
    g.outside.trans keep,g.deferred.preserved geo keep,g.conn,g.limit,g.work,g.tls,g.base,
    key.trans pos,group,flags,g.direction,params⟩,
    ⟨data.input.span.preserved geo keep,data.input.extent⟩,data.start,data.size,data.limit,
    saved,data.next,data.bound⟩

def saveSecondLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2089,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+2094,5,[(.write,cell p b 24,8)]⟩,
   ⟨b.entry+2099,4,[(.read,cell p b 0,1),(.write,cell p b 0,1)]⟩]

theorem saveSecondScope (e : Loaded l a) : Scoped os.profile a.b (saveSecondLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 96 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 2089) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 8,8)) (w _ (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2094) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 24,8)) (w _ (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2099) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 1 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact (show writes os.profile a.b (cell os.profile a.b 0) 1 from
        .inr (.inl (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))
  exact .empty

theorem saveSecond (e : Loaded l a) (c : Children Cpu)
    (h : GroupAt a s 2089 cur last payload xs ys q mark tag)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) :
    ∃ t, Route engine os.profile a.b c ((saveSecondLog os.profile a.b).map Observation.step) s t ∧
      KeyAt a t 2103 cur last payload xs ys (selectKey q tag off payload.length) mark := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2089 := f.pc
  have geo := e.geometry
  have room : 96 ≤ frame os.profile := by cases os <;> decide
  have can (d : Nat) (fit : d ≤ 24) : writes os.profile a.b (cell os.profile a.b d) 8 :=
    .inr (.inl (geo.frameWord (off := d) (by omega) (by decide)))
  let u1 := inst2089 s
  have r0 := at_inst2089 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 2094 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr0 : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [f.sp];rfl
  obtain ⟨fr1,store1⟩ := store_at (s := s) (t := u1) (w := cur)
    e f.frame (can 8 (by decide))
    (by rw [← addr0,← data.start];rfl)
  let u2 := inst2094 u1
  have r1 := at_inst2094 (s := u1) e fr1 f.live p1
  have p2 : u2.rip = a.b.entry + 2099 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have addr1 : s.regs.rsp+24 = cell os.profile a.b 24 := by rw [f.sp];rfl
  obtain ⟨fr2,store2⟩ := store_at (s := u1) (t := u2) (w := BitVec.ofNat 64 tag)
    e fr1 (can 24 (by decide))
    (by rw [← addr1,← h.code];rfl)
  let u3 := inst2099 u2
  have r2 := at_inst2099 (s := u2) e fr2 f.live p2
  have p3 : u3.rip = a.b.entry + 2103 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have addr2 : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  have one := Edit.word (i := 8) geo (by omega) store1
  have two := Edit.word (i := 24) geo (by omega) store2
  have pair : Edit os.profile a.b (bytes s.mem) (bytes u2.mem) 8 32 :=
    one.thenEdit two (by decide) (by decide)
  have old : wordAt (bytes u2.mem) (cell os.profile a.b 0) = indicators q := by
    rw [pair.atWord geo (by omega) (by decide),g.flags]
  have value : ((u2.mem.readSize .b u2.regs.rsp ||| 128) &&& 255) = indicators (selectKey q tag off payload.length) := by
    have pos : u2.regs.rsp = cell os.profile a.b 0 := addr2
    have full : u2.mem.readSize .q u2.regs.rsp = indicators q := by
      rw [pos,read_word _ _ (geo.frameFit (d := 0) (by omega)),old]
    have low : (u2.mem.readSize .q u2.regs.rsp).setWidth 8 = u2.mem.read u2.regs.rsp := by
      change (u2.mem.readN u2.regs.rsp 8).setWidth 8 = _
      rw [Mem.readN]
      simp
    have byte : u2.mem.readSize .b u2.regs.rsp = (u2.mem.read u2.regs.rsp).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,Size.bytes]
    rw [byte,← low,full,lowFlags,← selectedFlags q tag off payload.length,maskByte]
  have ok : Writable os.profile a.b (cell os.profile a.b 0) := by
    have fit : inside (a.b.scratch os.profile) (cell os.profile a.b 0) 1 :=
      geo.frameWord (by omega) (by decide)
    refine .inr (.inl ?_)
    unfold inside at fit
    unfold Region.Contains
    omega
  obtain ⟨fr3,store3⟩ := storeOctet (s := u2) (t := u3)
    (x := UInt8.ofBitVec ((indicators (selectKey q tag off payload.length)).setWidth 8)) fr2 ok
    (by rw [← addr2,← value];rfl)
  have flagEdit := Edit.byte (i := 0) geo (by omega) store3
  have flags := writeFlagByte (geo.frameFit (d := 0) (by omega)) old store3
  have path : Path engine os.profile a.b (saveSecondLog os.profile a.b) s u3 := by
    unfold saveSecondLog
    rw [← addr0,← addr1,← addr2]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,p2] using r0.append (r1.append r2)
  have run := Route.block (c := c) path (saveSecondScope e)
  have change : Edit os.profile a.b (bytes s.mem) (bytes u3.mem) 0 32 :=
    pair.thenEdit flagEdit (by decide) (by decide)
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u3.mem) :=
    fun v ok _ => change.outside geo (by omega) v ok
  have key : wordAt (bytes u3.mem) (cell os.profile a.b 8) = cur := by
    rw [flagEdit.atWord geo (by omega) (by decide),two.atWord geo (by omega) (by decide),
      store1,Quic.StreamFree.Registered.wordWritten]
  have group : wordAt (bytes u3.mem) (cell os.profile a.b 24) = BitVec.ofNat 64 tag := by
    rw [flagEdit.atWord geo (by omega) (by decide),store2,Quic.StreamFree.Registered.wordWritten]
  have saved : wordAt (bytes u3.mem) (cell os.profile a.b 16) = last := by
    rw [flagEdit.atWord geo (by omega) (by decide),two.atWord geo (by omega) (by decide),
      one.atWord geo (by omega) (by decide),data.endPtr]
  have params : ∀ xs, q.params = some xs →
      wordAt (bytes u3.mem) (cell os.profile a.b 80) = mark ∧
      wordAt (bytes u3.mem) (cell os.profile a.b 88) = endOf mark xs := by
    intro xs eq
    rw [change.atWord geo (k := 80) (by omega) (by decide),change.atWord geo (k := 88) (by omega) (by decide)]
    exact g.params _ eq
  exact ⟨_,run,⟨⟨fr3,f.live,p3,f.sp,f.ambient,keptLocal geo change (by decide) f.bank⟩,
    g.outside.trans keep,g.deferred.preserved geo keep,g.conn,g.limit,g.work,g.tls,g.base,
    key.trans pos,group,flags,g.direction,params⟩,
    ⟨data.input.span.preserved geo keep,data.input.extent⟩,data.start,data.size,data.limit,
    saved,data.next,data.bound⟩

end Quic.OnClientHello.X86_64.Inner
