import Proofs.QuicOnAckARM64Sweep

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

def sentBaseLog (b : Buffers) : List Event :=
  [⟨b.entry+164,4,[(.read,b.connection+2192,8)]⟩,
   ⟨b.entry+168,4,[]⟩]

theorem sentBaseScope (e : Loaded l a) : Scoped os.profile a.b (sentBaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 164)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2192,8)) (.inl (g.connHit (d := 2192) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sentBase (e : Loaded l a) (h : Sweep a q k m u z s 164) :
    ∃ t, Path engine os.profile a.b (sentBaseLog a.b) s t ∧
      Sweep a q k m u z t (if sent a.b u = 0 then 320 else 172) ∧ reg t 9 = (sent a.b u) := by
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+164 := act.pc
  have g := e.geometry
  have hit := g.connHit (d := 2192) (n := 8) (by decide) (by decide)
  have value : s.mem.read64 (reg s 19+2192) = sent a.b u := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 2192) (by decide)
  have r0 := at_inst164 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst164 u0
  change Path engine os.profile a.b [⟨a.b.entry+164,4,[(.read,reg u0 19+2192,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+168 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have val : reg u1 9 = sent a.b u := value
  have r1 := at_inst168 (s := u1) e act.frame act.live p1
  simp only [inst168,val] at r1
  by_cases take : sent a.b u = 0
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+(152) = a.b.entry+320 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+320}
    change Path engine os.profile a.b [⟨a.b.entry+168,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append (r1),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,value⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+(4) = a.b.entry+172 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+172}
    change Path engine os.profile a.b [⟨a.b.entry+168,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append (r1),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.selected⟩,value⟩

def rowCountLog (b : Buffers) : List Event :=
  [⟨b.entry+196,4,[]⟩]

theorem rowCountScope (e : Loaded l a) : Scoped os.profile a.b (rowCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rowCount (e : Loaded l a) (h : Walking a q k m u z v n s 196) :
    ∃ t, Path engine os.profile a.b (rowCountLog a.b) s t ∧
      Walking a q k m u z v n t (if n = 0 then 320 else 200) := by
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+196 := act.pc
  have val : reg u0 10 = n := h.left
  have r0 := at_inst196 (s := u0) e act.frame act.live p0
  simp only [inst196,val] at r0
  by_cases take : n = 0
  · rw [if_pos take] at r0 ⊢
    have tgt : u0.pc+(124) = a.b.entry+320 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r0
    let t := {u0 with pc := a.b.entry+320}
    change Path engine os.profile a.b [⟨a.b.entry+196,4,[]⟩] u0 t at r0
    exact ⟨t,r0,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.ptr,h.left⟩
  · rw [if_neg take] at r0 ⊢
    have tgt : u0.pc+(4) = a.b.entry+200 := by
      rw [p0];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r0
    let t := {u0 with pc := a.b.entry+200}
    change Path engine os.profile a.b [⟨a.b.entry+196,4,[]⟩] u0 t at r0
    exact ⟨t,r0,⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.ptr,h.left⟩

end Quic.OnAck.ARM64
