import Proofs.QuicOnClientHelloARM64InnerEntrySites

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

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Arm64

def versionSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+912,4,[]⟩,
   ⟨b.entry+916,4,[]⟩,
   ⟨b.entry+920,4,[]⟩]

theorem versionSizeScope (e : Loaded l a) : Scoped os.profile a.b (versionSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 912)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 916)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 920)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardVersionSize (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 912 cur xs ys q mark 43) :
    ∃ t, Route engine os.profile a.b c ((versionSizeLog a.b).map Observation.step) s t ∧
      FieldAt a t (if xs = [] then 1972 else 924) cur (endOf cur xs) q mark ∧
      Window a.b (bytes t.mem) cur (endOf cur xs) xs ys ∧
      reg t 21 = endOf cur xs := by
  have g := h.loop.scan
  have tail : Window a.b (bytes s.mem) cur (endOf cur xs) xs ys :=
    ⟨h.input,h.input.endOf_nat.symm⟩
  have p0 := g.exit.pc
  have r0 := at_inst912 (s := s) e g.exit.frame g.exit.live p0
  let u1 := inst912 s
  have p1 : u1.pc = a.b.entry + 916 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst916 (s := u1) e g.exit.frame g.exit.live p1
  let u2 := inst916 u1
  have p2 : u2.pc = a.b.entry + 920 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst920 (s := u2) e g.exit.frame g.exit.live p2
  have path : Path engine os.profile a.b (versionSizeLog a.b) s (inst920 u2) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .CS u2.pstate = decide (xs = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 0) (~~~reg s 21) true).2 = _
    rw [unsignedCarry,h.loop.cursor,h.start]
    simp only [tail.done]
  have run := Route.block (c := c) path (versionSizeScope e)
  rw [inst920,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u2.pc + 1052 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨g.exit.frame,g.exit.live,rfl,g.exit.sp,g.exit.ambient,g.exit.bank⟩,
      g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      h.start,h.loop.cursor⟩,tail,h.loop.cursor⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 924 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨g.exit.frame,g.exit.live,rfl,g.exit.sp,g.exit.ambient,g.exit.bank⟩,
      g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      h.start,h.loop.cursor⟩,tail,h.loop.cursor⟩

def groupsSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+1092,4,[]⟩]

theorem groupsSizeScope (e : Loaded l a) : Scoped os.profile a.b (groupsSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1092)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem groupsSize (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 1092 cur xs ys q mark 10) :
    ∃ t, Route engine os.profile a.b c ((groupsSizeLog a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .groups) cur (endOf cur xs) q mark ∧
      Window a.b (bytes t.mem) cur (endOf cur xs) xs ys ∧
      reg t 21 = endOf cur xs := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1092 := f.pc
  have r0 := at_inst1092 e f.frame f.live p0
  let u := inst1092 s
  have p1 : u.pc = a.b.entry + 1096 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (groupsSizeLog a.b) s u := r0
  exact ⟨_,.block path (groupsSizeScope e),⟨⟨⟨f.frame,f.live,p1,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
    h.start,h.loop.cursor⟩,⟨h.input,h.input.endOf_nat.symm⟩,h.loop.cursor⟩

def sharesSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+1300,4,[]⟩]

theorem sharesSizeScope (e : Loaded l a) : Scoped os.profile a.b (sharesSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sharesSize (e : Loaded l a) (c : Children Arm64.State)
    (h : PayloadAt a s 1300 cur xs ys q mark 51) :
    ∃ t, Route engine os.profile a.b c ((sharesSizeLog a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .shares) cur (endOf cur xs) q mark ∧
      Window a.b (bytes t.mem) cur (endOf cur xs) xs ys ∧
      reg t 21 = endOf cur xs := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1300 := f.pc
  have r0 := at_inst1300 e f.frame f.live p0
  let u := inst1300 s
  have p1 : u.pc = a.b.entry + 1304 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (sharesSizeLog a.b) s u := r0
  exact ⟨_,.block path (sharesSizeScope e),⟨⟨⟨f.frame,f.live,p1,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
    h.start,h.loop.cursor⟩,⟨h.input,h.input.endOf_nat.symm⟩,h.loop.cursor⟩

end Quic.OnClientHello.ARM64.Inner
