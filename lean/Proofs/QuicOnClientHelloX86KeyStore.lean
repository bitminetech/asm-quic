import Proofs.QuicOnClientHelloX86KeyStoreSites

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

def keyStoreLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1906,5,[(.write,cell p b 72,8)]⟩,
   ⟨b.entry+1911,3,[]⟩,
   ⟨b.entry+1914,5,[(.read,cell p b 16,8)]⟩]

theorem keyStoreScope (e : Loaded l a) : Scoped os.profile a.b (keyStoreLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1906)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 72,8))
      (show writes os.profile a.b (cell os.profile a.b 72) 8 from
        .inr (.inl (g.frameWord (off := 72) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1911)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 1914) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  exact .empty

theorem keyStore (e : Loaded l a) (c : Children Cpu) {tag : Nat}
    (entry : ElementAt a s (afterField .shareGroup) cur last xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((keyStoreLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .shareLength) cur last q mark ∧
      Window a.b (bytes t.mem) cur last xs ys ∧
      t.regs.r12 = last ∧ wordAt (bytes t.mem) (cell os.profile a.b 16) = last ∧
      TagAt a t tag := by
  have h := entry.val
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 1906 := f.pc
  let u1 := inst1906 s
  have r0 := at_inst1906 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 1911 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have geo := e.geometry
  have addr : s.regs.rsp+72 = cell os.profile a.b 72 := by rw [f.sp];rfl
  obtain ⟨fr,store⟩ := store_at (t := u1) (x := cell os.profile a.b 72) (w := BitVec.ofNat 64 tag)
    e f.frame (.inr (.inl (geo.frameWord (by cases os <;> decide) (by decide))))
    (by rw [← addr,← h.value];rfl)
  have change := Edit.word (i := 72) geo (by cases os <;> decide) store
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u1.mem) :=
    fun v ok _ => change.outside geo (by cases os <;> decide) v ok
  let u2 := inst1911 u1
  have r1 := at_inst1911 (s := u1) e fr f.live p1
  have p2 : u2.rip = a.b.entry + 1914 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst1914 u2
  have r2 := at_inst1914 (s := u2) e fr f.live p2
  have p3 : u3.rip = a.b.entry + 1919 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have saved : wordAt (bytes u1.mem) (cell os.profile a.b 16) = last :=
    (change.atWord geo (k := 16) (by cases os <;> decide) (by decide)).trans entry.endPtr
  have addr2 : u2.regs.rsp+16 = cell os.profile a.b 16 := by rw [show u2.regs.rsp = _ from f.sp];rfl
  have stop : u3.regs.rsi = last := by
    change u2.mem.readSize .q (u2.regs.rsp+16) = _
    rw [addr2,read_word _ _ (geo.frameFit (d := 16) (by cases os <;> decide))]
    exact saved
  have path : Path engine os.profile a.b (keyStoreLog os.profile a.b) s u3 := by
    unfold keyStoreLog
    rw [← addr,← addr2]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p2,p0,p1] using r0.append (r1.append (r2))
  refine ⟨_,.block path (keyStoreScope e),⟨⟨⟨fr,f.live,p3,f.sp,f.ambient,keptLocal geo change (by decide) f.bank⟩,
    g.outside.trans keep,g.deferred.preserved geo keep,g.conn,g.limit,g.work,g.tls,g.base,?_,?_,?_,g.direction,?_⟩,
    h.next,stop⟩,⟨h.input.span.preserved geo keep,h.input.extent⟩,h.limit,saved,?_⟩
  · exact (change.atWord geo (k := 8) (by cases os <;> decide) (by decide)).trans g.key
  · exact (change.atWord geo (k := 24) (by cases os <;> decide) (by decide)).trans g.group
  · exact (change.atWord geo (k := 0) (by cases os <;> decide) (by decide)).trans g.flags
  · intro data eq
    obtain ⟨lo,hi⟩ := g.params _ eq
    exact ⟨(change.atWord geo (k := 80) (by cases os <;> decide) (by decide)).trans lo,
      (change.atWord geo (k := 88) (by cases os <;> decide) (by decide)).trans hi⟩
  · change wordAt (bytes u1.mem) _ = _
    rw [store,Quic.StreamFree.Registered.wordWritten]

end Quic.OnClientHello.X86_64.Inner
