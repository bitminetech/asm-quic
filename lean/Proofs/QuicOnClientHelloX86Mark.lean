import Proofs.QuicOnClientHelloMarkPair
import Proofs.QuicOnClientHelloX86Duplicate

namespace Quic.OnClientHello.X86_64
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
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

def saveParamsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2292,5,[(.write,cell p b 80,8)]⟩,
   ⟨b.entry+2297,5,[(.write,cell p b 88,8)]⟩,
   ⟨b.entry+2302,4,[(.read,cell p b 0,1),(.write,cell p b 0,1)]⟩,
   ⟨b.entry+2306,5,[]⟩]

theorem saveParamsScope (e : Loaded l a) : Scoped os.profile a.b (saveParamsLog os.profile a.b) := by
  have g := e.geometry
  have w (d : Nat) (small : d ≤ 88) : writes os.profile a.b (cell os.profile a.b d) 8 := by
    have room : 96 ≤ frame os.profile := by cases os <;> decide
    exact .inr (.inl (g.frameWord (off := d) (by omega) (by decide)))
  refine Scoped.cons (g.observed (d := 2292) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 80,8)) (w _ (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2297) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,cell os.profile a.b 88,8)) (w _ (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 2302) (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (show reads os.profile a.b (cell os.profile a.b 0) 1 from
        .inr (.inr (.inl (g.frameRead (d := 0) (by cases os <;> decide) (by decide)))))
    · exact (show writes os.profile a.b (cell os.profile a.b 0) 1 from
        .inr (.inl (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))
  refine Scoped.cons (g.observed (d := 2306) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem saveParameters (e : Loaded l a) (c : Children Cpu)
    (h : MarkAt a s 2292 cur payload xs q mark) (fresh : q.params = none) :
    ∃ t, Route engine os.profile a.b c ((saveParamsLog os.profile a.b).map Observation.step) s t ∧
      LoopAt a t 823 (endOf cur payload) xs (remember q payload) cur := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 2292 := f.pc
  have geo := e.geometry
  have room : 96 ≤ frame os.profile := by cases os <;> decide
  have can (d : Nat) (fit : d ≤ 88) : writes os.profile a.b (cell os.profile a.b d) 8 :=
    .inr (.inl (geo.frameWord (off := d) (by omega) (by decide)))
  let u1 := inst2292 s
  have r0 := at_inst2292 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 2297 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr0 : s.regs.rsp+80 = cell os.profile a.b 80 := by rw [f.sp];rfl
  obtain ⟨fr1,store1⟩ := store_at (s := s) (t := u1) (w := cur)
    e f.frame (can 80 (by decide))
    (by rw [← addr0,← h.start];rfl)
  let u2 := inst2297 u1
  have r1 := at_inst2297 (s := u1) e fr1 f.live p1
  have p2 : u2.rip = a.b.entry + 2302 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have addr1 : s.regs.rsp+88 = cell os.profile a.b 88 := by rw [f.sp];rfl
  obtain ⟨fr2,store2⟩ := store_at (s := u1) (t := u2) (w := (endOf cur payload))
    e fr1 (can 88 (by decide))
    (by rw [← addr1,← h.loop.cursor];rfl)
  let u3 := inst2302 u2
  have r2 := at_inst2302 (s := u2) e fr2 f.live p2
  have p3 : u3.rip = a.b.entry + 2306 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have addr2 : s.regs.rsp = cell os.profile a.b 0 := by simp [f.sp,cell]
  obtain ⟨pair,lo,hi⟩ := markPair (d := 80) geo (by omega) store1 store2
  have old : wordAt (bytes u2.mem) (cell os.profile a.b 0) = indicators q := by
    rw [pair.atWord geo (by omega) (by decide),g.flags]
  have value : ((u2.mem.readSize .b u2.regs.rsp ||| 16) &&& 255) = indicators (remember q payload) := by
    have pos : u2.regs.rsp = cell os.profile a.b 0 := addr2
    have full : u2.mem.readSize .q u2.regs.rsp = indicators q := by
      rw [pos,read_word _ _ (geo.frameFit (d := 0) (by omega)),old]
    have low : (u2.mem.readSize .q u2.regs.rsp).setWidth 8 = u2.mem.read u2.regs.rsp := by
      change (u2.mem.readN u2.regs.rsp 8).setWidth 8 = _
      rw [Mem.readN]
      simp
    have byte : u2.mem.readSize .b u2.regs.rsp = (u2.mem.read u2.regs.rsp).setWidth 64 := by
      simp [Mem.readSize,Mem.readN,Size.bytes]
    rw [byte,← low,full,lowFlags,← rememberParams (payload := payload) fresh,maskByte]
  have ok : Writable os.profile a.b (cell os.profile a.b 0) := by
    have fit : inside (a.b.scratch os.profile) (cell os.profile a.b 0) 1 :=
      geo.frameWord (by omega) (by decide)
    refine .inr (.inl ?_)
    unfold inside at fit
    unfold Region.Contains
    omega
  obtain ⟨fr3,store3⟩ := storeOctet (s := u2) (t := u3)
    (x := UInt8.ofBitVec ((indicators (remember q payload)).setWidth 8)) fr2 ok
    (by rw [← addr2,← value];rfl)
  have flagEdit := Edit.byte (i := 0) geo (by omega) store3
  have flags := writeFlagByte (geo.frameFit (d := 0) (by omega)) old store3
  let u4 := inst2306 u3
  have r3 := at_inst2306 (s := u3) e fr3 f.live p3
  have path : Path engine os.profile a.b (saveParamsLog os.profile a.b) s u4 := by
    unfold saveParamsLog
    rw [← addr0,← addr1,← addr2]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p0,p1,p2,p3] using
      r0.append (r1.append (r2.append r3))
  have run := Route.block (c := c) path (saveParamsScope e)
  have target : u3.rip+5+(-1488) = a.b.entry+823 := by
    rw [p3];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+823) = true :=
    (e.executable _ (geo.site (d := 823) (by rw [size os];decide))).2
  unfold u4 inst2306 at run
  rw [target,Cpu.setRipChecked,if_pos canon] at run
  have change : Edit os.profile a.b (bytes s.mem) (bytes u3.mem) 0 96 :=
    pair.thenEdit flagEdit (by decide) (by decide)
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u3.mem) :=
    fun v ok _ => change.outside geo room v ok
  refine ⟨_,run,⟨⟨fr3,f.live,rfl,f.sp,f.ambient,keptLocal geo change (by decide) f.bank⟩,
    g.outside.trans keep,?_,g.conn,g.limit,g.work,g.tls,g.base,?_,?_,flags,g.direction,?_⟩,
    h.loop.input.preserved geo keep,h.loop.cursor⟩
  · exact rememberDeferred (h.input.preserved geo keep)
  · change wordAt (bytes u3.mem) (cell os.profile a.b 8) = _
    rw [flagEdit.atWord geo (by omega) (by decide),pair.atWord geo (by omega) (by decide)]
    exact g.key
  · change wordAt (bytes u3.mem) (cell os.profile a.b 24) = _
    rw [flagEdit.atWord geo (by omega) (by decide),pair.atWord geo (by omega) (by decide)]
    exact g.group
  · intro data eq
    change some payload = some data at eq
    cases eq
    exact ⟨(flagEdit.atWord geo (k := 80) (by omega) (by decide)).trans lo,
      (flagEdit.atWord geo (k := 88) (by omega) (by decide)).trans hi⟩

end Quic.OnClientHello.X86_64
