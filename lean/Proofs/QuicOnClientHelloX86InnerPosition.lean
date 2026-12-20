import Proofs.QuicOnClientHelloX86InnerTest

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

def versionsPositionLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1248,3,[]⟩,
   ⟨b.entry+1251,5,[(.read,cell p b 16,8)]⟩]

theorem versionsPositionScope (e : Loaded l a) : Scoped os.profile a.b (versionsPositionLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 1251) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  exact .empty

theorem versionsPosition (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s 1248 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((versionsPositionLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t 1256 cur last q mark ∧
      EntriesAt a t 1256 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst1248 (s := s) e f.frame f.live p0
  let u := inst1248 s
  have p1 : u.rip = a.b.entry + 1251 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1251 (s := u) e f.frame f.live p1
  let t := inst1251 u
  have addr : u.regs.rsp+16 = cell os.profile a.b 16 := by rw [show u.regs.rsp = _ from f.sp];rfl
  have path : Path engine os.profile a.b (versionsPositionLog os.profile a.b) s t := by
    simpa [observe,versionsPositionLog,Ea.addr,Ea.offset,Regs.get,p0,p1,← addr] using r0.append r1
  have stop : t.regs.rsi = last := by
    change u.mem.readSize .q (u.regs.rsp+16) = _
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact h.endPtr
  have pc : t.rip = a.b.entry + 1256 := by
    change u.rip + 5 = _
    rw [p1,BitVec.add_assoc];rfl
  have live : ScanAt a t 1256 q mark :=
    ⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,
      g.base,g.key,g.group,g.flags,g.direction,g.params⟩
  exact ⟨t,.block path (versionsPositionScope e),⟨live,h.next,stop⟩,live,h.input,h.next,h.limit,h.endPtr⟩

def groupsPositionLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1518,3,[]⟩,
   ⟨b.entry+1521,5,[(.read,cell p b 16,8)]⟩]

theorem groupsPositionScope (e : Loaded l a) : Scoped os.profile a.b (groupsPositionLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1518)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 1521) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  exact .empty

theorem groupsPosition (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s 1518 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((groupsPositionLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t 1526 cur last q mark ∧
      EntriesAt a t 1526 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst1518 (s := s) e f.frame f.live p0
  let u := inst1518 s
  have p1 : u.rip = a.b.entry + 1521 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1521 (s := u) e f.frame f.live p1
  let t := inst1521 u
  have addr : u.regs.rsp+16 = cell os.profile a.b 16 := by rw [show u.regs.rsp = _ from f.sp];rfl
  have path : Path engine os.profile a.b (groupsPositionLog os.profile a.b) s t := by
    simpa [observe,groupsPositionLog,Ea.addr,Ea.offset,Regs.get,p0,p1,← addr] using r0.append r1
  have stop : t.regs.rsi = last := by
    change u.mem.readSize .q (u.regs.rsp+16) = _
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact h.endPtr
  have pc : t.rip = a.b.entry + 1526 := by
    change u.rip + 5 = _
    rw [p1,BitVec.add_assoc];rfl
  have live : ScanAt a t 1526 q mark :=
    ⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,
      g.base,g.key,g.group,g.flags,g.direction,g.params⟩
  exact ⟨t,.block path (groupsPositionScope e),⟨live,h.next,stop⟩,live,h.input,h.next,h.limit,h.endPtr⟩

def sharesPositionLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1796,3,[]⟩,
   ⟨b.entry+1799,5,[(.read,cell p b 16,8)]⟩]

theorem sharesPositionScope (e : Loaded l a) : Scoped os.profile a.b (sharesPositionLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1796)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.restoreRead (off := 1799) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  exact .empty

theorem sharesPosition (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s 1796 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((sharesPositionLog os.profile a.b).map Observation.step) s t ∧
      FieldAt a t 1804 cur last q mark ∧
      EntriesAt a t 1804 cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst1796 (s := s) e f.frame f.live p0
  let u := inst1796 s
  have p1 : u.rip = a.b.entry + 1799 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1799 (s := u) e f.frame f.live p1
  let t := inst1799 u
  have addr : u.regs.rsp+16 = cell os.profile a.b 16 := by rw [show u.regs.rsp = _ from f.sp];rfl
  have path : Path engine os.profile a.b (sharesPositionLog os.profile a.b) s t := by
    simpa [observe,sharesPositionLog,Ea.addr,Ea.offset,Regs.get,p0,p1,← addr] using r0.append r1
  have stop : t.regs.rsi = last := by
    change u.mem.readSize .q (u.regs.rsp+16) = _
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact h.endPtr
  have pc : t.rip = a.b.entry + 1804 := by
    change u.rip + 5 = _
    rw [p1,BitVec.add_assoc];rfl
  have live : ScanAt a t 1804 q mark :=
    ⟨⟨f.frame,f.live,pc,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,
      g.base,g.key,g.group,g.flags,g.direction,g.params⟩
  exact ⟨t,.block path (sharesPositionScope e),⟨live,h.next,stop⟩,live,h.input,h.next,h.limit,h.endPtr⟩

end Quic.OnClientHello.X86_64.Inner
