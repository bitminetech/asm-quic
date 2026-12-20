import Proofs.QuicOnClientHelloARM64InnerTestSites

namespace Quic.OnClientHello.ARM64.Inner
open Quic.Baseline Quic.OnClientHello.Registered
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
open Arm64

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

variable {cur last mark : Address} {xs ys : Wire} {q : Offers}

def versionsTestLog (b : Buffers) : List Event :=
  [⟨b.entry+988,4,[]⟩,
   ⟨b.entry+992,4,[]⟩]

theorem versionsTestScope (e : Loaded l a) : Scoped os.profile a.b (versionsTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 988)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 992)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionsTest (e : Loaded l a) (c : Children Arm64.State)
    (h : EntriesAt a s 988 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((versionsTestLog a.b).map Observation.step) s t ∧
      EntriesAt a t (if xs = [] then 660 else 996) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst988 (s := s) e f.frame f.live p0
  let u := inst988 s
  have p1 : u.pc = a.b.entry + 992 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst992 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (versionsTestLog a.b) s (inst992 u) := by
    exact r0.append r1
  have flag : ConditionHolds .CS u.pstate = decide (xs = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 0) (~~~reg s 25) true).2 = _
    rw [unsignedCarry,h.next,h.endPtr]
    simp only [h.input.done]
  have run := Route.block (c := c) path (versionsTestScope e)
  rw [inst992,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.pc + (-332) = a.b.entry + 660 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.pc + 4 = a.b.entry + 996 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩

def groupsTestLog (b : Buffers) : List Event :=
  [⟨b.entry+1184,4,[]⟩,
   ⟨b.entry+1188,4,[]⟩]

theorem groupsTestScope (e : Loaded l a) : Scoped os.profile a.b (groupsTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1184)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1188)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem groupsTest (e : Loaded l a) (c : Children Arm64.State)
    (h : EntriesAt a s 1184 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((groupsTestLog a.b).map Observation.step) s t ∧
      EntriesAt a t (if xs = [] then 660 else 1192) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst1184 (s := s) e f.frame f.live p0
  let u := inst1184 s
  have p1 : u.pc = a.b.entry + 1188 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1188 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (groupsTestLog a.b) s (inst1188 u) := by
    exact r0.append r1
  have flag : ConditionHolds .CS u.pstate = decide (xs = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 0) (~~~reg s 25) true).2 = _
    rw [unsignedCarry,h.next,h.endPtr]
    simp only [h.input.done]
  have run := Route.block (c := c) path (groupsTestScope e)
  rw [inst1188,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.pc + (-528) = a.b.entry + 660 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1192 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩

def sharesTestLog (b : Buffers) : List Event :=
  [⟨b.entry+1392,4,[]⟩,
   ⟨b.entry+1396,4,[]⟩]

theorem sharesTestScope (e : Loaded l a) : Scoped os.profile a.b (sharesTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1392)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1396)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sharesTest (e : Loaded l a) (c : Children Arm64.State)
    (h : EntriesAt a s 1392 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((sharesTestLog a.b).map Observation.step) s t ∧
      EntriesAt a t (if xs = [] then 660 else 1400) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have r0 := at_inst1392 (s := s) e f.frame f.live p0
  let u := inst1392 s
  have p1 : u.pc = a.b.entry + 1396 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1396 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (sharesTestLog a.b) s (inst1396 u) := by
    exact r0.append r1
  have flag : ConditionHolds .CS u.pstate = decide (xs = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 0) (~~~reg s 25) true).2 = _
    rw [unsignedCarry,h.next,h.endPtr]
    simp only [h.input.done]
  have run := Route.block (c := c) path (sharesTestScope e)
  rw [inst1396,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.pc + (-736) = a.b.entry + 660 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1400 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩

end Quic.OnClientHello.ARM64.Inner
