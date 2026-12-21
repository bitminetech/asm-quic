import Proofs.QuicOnAckARM64HistoryGuard

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def trailerLog (b : Buffers) : List Event :=
  [⟨b.entry+172,4,[(.read,b.connection+2200,8)]⟩,
   ⟨b.entry+176,4,[]⟩,
   ⟨b.entry+180,4,[]⟩]

theorem trailerScope (e : Loaded l a) : Scoped os.profile a.b (trailerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 172)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2200,8)) (.inl (g.connHit (d := 2200) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 176)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem locateTrailer (e : Loaded l a) (h : Sweep a q k m u z s 172)
    (sentBase : reg s 9 = (sent a.b u)) :
    ∃ t, Path engine os.profile a.b (trailerLog a.b) s t ∧
      Sweep a q k m u z t 184 ∧ reg t 9 = (trailer a.b u) := by
  have g := e.geometry
  have act := h.active
  have hit := g.connHit (d := 2200) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have val : s.mem.read64 (reg s 19+2200) = capacity a.b u := by
    erw [act.connection,read_word _ _ fit]
    exact h.bank.field g (d := 2200) (by decide)
  have p0 : u0.pc = a.b.entry+172 := act.pc
  have r0 := at_inst172 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst172 u0
  change Path engine os.profile a.b [⟨a.b.entry+172,4,[(.read,reg u0 19+2200,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+176 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst176 (s := u1) e act.frame act.live p1
  let u2 := inst176 u1
  change Path engine os.profile a.b [⟨a.b.entry+176,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+180 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst180 (s := u2) e act.frame act.live p2
  let u3 := inst180 u2
  change Path engine os.profile a.b [⟨a.b.entry+180,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+184 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,?_⟩
  change reg s 27 + (reg s 9 + (s.mem.read64 (reg s 19+2200) <<< 7)) = _
  rw [val,sentBase,act.arena];rfl

def arrayLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+184,4,[(.read,v+16,8)]⟩,
   ⟨b.entry+188,4,[(.read,v,8)]⟩,
   ⟨b.entry+192,4,[]⟩]

theorem arrayScope (e : Loaded l a) (layout : Block24 a.b v) : Scoped os.profile a.b (arrayLog a.b v) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 184)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v+16,8)) (.inl (layout.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 188)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,v,8)) (.inl (layout.first g)))) ?_
  refine Scoped.cons (g.observed (d := 192)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem locateArray (e : Loaded l a) (h : Sweep a q k m u z s 184)
    (pointer : reg s 9 = (trailer a.b u)) (layout : Block24 a.b (trailer a.b u)) :
    ∃ t, Path engine os.profile a.b (arrayLog a.b (trailer a.b u)) s t ∧
      Walking a q k m u z (historyBase a.b u) (historyCount a.b u) t 196 := by
  have g := e.geometry
  have act := h.active
  have hit0 := layout.hit g (d := 16) (by decide)
  have hit1 := layout.first g
  have fit0 := subvalid g.state hit0
  have fit1 := subvalid g.state hit1
  let u0 := s
  have left : s.mem.read64 (reg s 9+16) = historyCount a.b u := by
    erw [pointer,read_word _ _ fit0]
    exact h.bank.stateWord g hit0
  have base : s.mem.read64 (reg s 9) = wordAt u (trailer a.b u) := by
    erw [pointer,read_word _ _ fit1]
    exact h.bank.stateWord g hit1
  have p0 : u0.pc = a.b.entry+184 := act.pc
  have r0 := at_inst184 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [pointer];exact .inl hit0))
  let u1 := inst184 u0
  change Path engine os.profile a.b [⟨a.b.entry+184,4,[(.read,reg u0 9+16,8)]⟩] u0 u1 at r0
  rw [pointer] at r0
  have p1 : u1.pc = a.b.entry+188 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have addr : reg u1 9 = trailer a.b u := pointer
  have r1 := at_inst188 (s := u1) e act.frame act.live p1 (act.frame.read e _ _ (by rw [addr];exact .inl hit1))
  let u2 := inst188 u1
  change Path engine os.profile a.b [⟨a.b.entry+188,4,[(.read,reg u1 9,8)]⟩] u1 u2 at r1
  rw [addr] at r1
  have p2 : u2.pc = a.b.entry+192 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst192 (s := u2) e act.frame act.live p2
  let u3 := inst192 u2
  change Path engine os.profile a.b [⟨a.b.entry+192,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+196 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append (r2)),⟨⟨act.frame,p3,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,?_,left⟩
  change reg s 27 + s.mem.read64 (reg s 9) = _
  rw [base,act.arena];rfl

end Quic.OnAck.ARM64
