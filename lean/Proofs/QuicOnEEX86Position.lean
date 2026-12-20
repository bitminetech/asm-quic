import Proofs.QuicOnEEX86PositionSites

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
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
variable {q : Pending} {mark cur : Address} {xs : Wire} {tag : Nat}

theorem keepSaved {m t : Bytes} {i j : Nat} (g : Geometry os.profile a.b)
    (h : Saved os.profile a.b m (saved a.initial)) (change : Edit os.profile a.b m t i j)
    (bound : j ≤ 88) : Saved os.profile a.b t (saved a.initial) := by
  constructor
  intro d v mem
  have fit : d+8 ≤ frame os.profile ∧ 88 ≤ d := by
    simp only [saved,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      cases os <;> decide
  rw [change.atWord g fit.1 (.inr (Nat.le_trans bound fit.2)),h.value d v mem]

def positionTagLog (b : Buffers) : List Event :=
  [⟨b.entry+154,3,[]⟩,
   ⟨b.entry+157,3,[]⟩]

theorem positionTagScope (e : Loaded l a) : Scoped os.profile a.b (positionTagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 154)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 157)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem positionTag (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 154 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((positionTagLog a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .tag) cur q mark ∧ Span a.b (bytes t.mem) cur xs := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 154 := f.pc
  let u1 := inst154 s
  have r0 := at_inst154 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 157 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst157 u1
  have r1 := at_inst157 (s := u1) e f.frame f.live p1
  have p2 : u2.rip = a.b.entry + 160 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (positionTagLog a.b) s u2 := by
    simpa [observe,positionTagLog,p0,p1] using r0.append (r1)
  exact ⟨_,.block path (positionTagScope e),⟨⟨⟨f.frame,f.live,p2,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,
    h.cursor,g.limit⟩,h.input⟩

def positionLengthLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+262,5,[(.write,cell p b 8,8)]⟩,
   ⟨b.entry+267,3,[]⟩,
   ⟨b.entry+270,3,[]⟩]

theorem positionLengthScope (e : Loaded l a) : Scoped os.profile a.b (positionLengthLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 262)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 8,8))
      (show writes os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inl (g.frameWord (off := 8) (by cases os <;> decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 267)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 270)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem positionLength (e : Loaded l a) (c : Children Cpu)
    (h : ValueAt a s 262 cur xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((positionLengthLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .length) cur q mark ∧ Span a.b (bytes t.mem) cur xs ∧
      TagAt a t tag := by
  have g := h.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 262 := f.pc
  let u1 := inst262 s
  have r0 := at_inst262 (s := s) e f.frame f.live p0
  have p1 : u1.rip = a.b.entry + 267 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have geo := e.geometry
  have addr : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [f.sp];rfl
  obtain ⟨fr,store⟩ := store_at (t := u1) (x := cell os.profile a.b 8) (w := BitVec.ofNat 64 tag)
    e f.frame (.inr (.inl (geo.frameWord (by cases os <;> decide) (by decide))))
    (by rw [← addr,← h.value];rfl)
  have change := Edit.word (i := 8) geo (by cases os <;> decide) store
  have keep : Unpublished os.profile a.b (bytes s.mem) (bytes u1.mem) :=
    fun v ok _ => change.outside geo (by cases os <;> decide) v ok
  let u2 := inst267 u1
  have r1 := at_inst267 (s := u1) e fr f.live p1
  have p2 : u2.rip = a.b.entry + 270 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst270 u2
  have r2 := at_inst270 (s := u2) e fr f.live p2
  have p3 : u3.rip = a.b.entry + 273 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (positionLengthLog os.profile a.b) s u3 := by
    unfold positionLengthLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Size.bytes,Regs.get,p2,p0,p1] using r0.append (r1.append (r2))
  refine ⟨_,.block path (positionLengthScope e),⟨⟨⟨fr,f.live,p3,f.sp,f.ambient,keepSaved geo f.bank change (by decide)⟩,
    g.outside.trans keep,g.deferred.preserved geo keep,g.conn,g.limit,g.work,?_,g.direction,?_⟩,
    h.next,g.limit⟩,h.input.preserved geo keep,?_⟩
  · exact (change.atWord geo (k := 0) (by cases os <;> decide) (by decide)).trans g.flags
  · intro data eq
    obtain ⟨lo,hi⟩ := g.params _ eq
    exact ⟨(change.atWord geo (k := 16) (by cases os <;> decide) (by decide)).trans lo,
      (change.atWord geo (k := 24) (by cases os <;> decide) (by decide)).trans hi⟩
  · change wordAt (bytes u1.mem) _ = _
    rw [store,Quic.StreamFree.Registered.wordWritten]

end Quic.OnEE.X86_64
