import Proofs.QuicOnEETag
import Proofs.QuicOnEEARM64DispatchSites

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Arm64
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def protocolTagLog (b : Buffers) : List Event :=
  [⟨b.entry+328,4,[]⟩,
   ⟨b.entry+332,4,[]⟩]

theorem protocolTagScope (e : Loaded l a) : Scoped os.profile a.b (protocolTagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem protocolTag (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 328 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((protocolTagLog a.b).map Observation.step) s t ∧
      PayloadAt a t (if tag ≠ 16 then 432 else 336) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 16 ↔ tag = 16 :=
    smallEq (b := 16) bound (by decide)
  have p0 : s.pc = a.b.entry + 328 := f.pc
  have r0 := at_inst328 e f.frame f.live p0
  let u := inst328 s
  have p1 : u.pc = a.b.entry + 332 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst332 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (protocolTagLog a.b) s (inst332 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (tag ≠ 16) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 24) (~~~16#64) true).2 = _
    have key : reg s 24 = BitVec.ofNat 64 tag := h.key
    rw [cmpNE,key]
    exact decide_eq_decide.mpr (not_congr eq)
  have run := Route.block (c := c) path (protocolTagScope e)
  rw [inst332,flag] at run
  by_cases other : tag ≠ 16
  · simp only [decide_eq_true_eq,if_pos other] at run ⊢
    have target : u.pc + (100) = a.b.entry + 432 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩
  · simp only [decide_eq_true_eq,if_neg other] at run ⊢
    have target : u.pc + 4 = a.b.entry + 336 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩

def protocolSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+336,4,[]⟩,
   ⟨b.entry+340,4,[]⟩]

theorem protocolSizeScope (e : Loaded l a) : Scoped os.profile a.b (protocolSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 340)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem protocolSize (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 336 cur payload xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((protocolSizeLog a.b).map Observation.step) s t ∧
      PayloadAt a t (if payload.length ≠ 9 then 492 else 344) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 payload.length = 9 ↔ payload.length = 9 :=
    smallEq (b := 9) h.bound (by decide)
  have p0 : s.pc = a.b.entry + 336 := f.pc
  have r0 := at_inst336 e f.frame f.live p0
  let u := inst336 s
  have p1 : u.pc = a.b.entry + 340 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst340 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (protocolSizeLog a.b) s (inst340 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (payload.length ≠ 9) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~9#64) true).2 = _
    rw [cmpNE,h.size]
    exact decide_eq_decide.mpr (not_congr eq)
  have run := Route.block (c := c) path (protocolSizeScope e)
  rw [inst340,flag] at run
  by_cases other : payload.length ≠ 9
  · simp only [decide_eq_true_eq,if_pos other] at run ⊢
    have target : u.pc + (152) = a.b.entry + 492 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩
  · simp only [decide_eq_true_eq,if_neg other] at run ⊢
    have target : u.pc + 4 = a.b.entry + 344 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩

def parametersTagLog (b : Buffers) : List Event :=
  [⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,4,[]⟩]

theorem parametersTagScope (e : Loaded l a) : Scoped os.profile a.b (parametersTagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem parametersTag (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 432 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((parametersTagLog a.b).map Observation.step) s t ∧
      PayloadAt a t (if tag ≠ 57 then 132 else 440) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 57 ↔ tag = 57 :=
    smallEq (b := 57) bound (by decide)
  have p0 : s.pc = a.b.entry + 432 := f.pc
  have r0 := at_inst432 e f.frame f.live p0
  let u := inst432 s
  have p1 : u.pc = a.b.entry + 436 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst436 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (parametersTagLog a.b) s (inst436 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (tag ≠ 57) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 24) (~~~57#64) true).2 = _
    have key : reg s 24 = BitVec.ofNat 64 tag := h.key
    rw [cmpNE,key]
    exact decide_eq_decide.mpr (not_congr eq)
  have run := Route.block (c := c) path (parametersTagScope e)
  rw [inst436,flag] at run
  by_cases other : tag ≠ 57
  · simp only [decide_eq_true_eq,if_pos other] at run ⊢
    have target : u.pc + (-304) = a.b.entry + 132 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩
  · simp only [decide_eq_true_eq,if_neg other] at run ⊢
    have target : u.pc + 4 = a.b.entry + 440 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩

end Quic.OnEE.ARM64
