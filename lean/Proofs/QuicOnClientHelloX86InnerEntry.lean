import Proofs.QuicOnClientHelloX86InnerEntrySites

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

def versionSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+1141,3,[]⟩,
   ⟨b.entry+1144,3,[]⟩,
   ⟨b.entry+1147,3,[]⟩,
   ⟨b.entry+1150,6,[]⟩]

theorem versionSizeScope (e : Loaded l a) : Scoped os.profile a.b (versionSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1141)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1147)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1150)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardVersionSize (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1141 cur xs ys q mark 43) :
    ∃ t, Route engine os.profile a.b c ((versionSizeLog a.b).map Observation.step) s t ∧
      FieldAt a t (if xs = [] then 2464 else 1156) cur (endOf cur xs) q mark ∧
      Window a.b (bytes t.mem) cur (endOf cur xs) xs ys ∧
      t.regs.r12 = endOf cur xs := by
  have g := h.loop.scan
  have tail : Window a.b (bytes s.mem) cur (endOf cur xs) xs ys :=
    ⟨h.input,h.input.endOf_nat.symm⟩
  have p0 := g.exit.pc
  have r0 := at_inst1141 (s := s) e g.exit.frame g.exit.live p0
  let u1 := inst1141 s
  have p1 : u1.rip = a.b.entry + 1144 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1144 (s := u1) e g.exit.frame g.exit.live p1
  let u2 := inst1144 u1
  have p2 : u2.rip = a.b.entry + 1147 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1147 (s := u2) e g.exit.frame g.exit.live p2
  let u3 := inst1147 u2
  have p3 : u3.rip = a.b.entry + 1150 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst1150 (s := u3) e g.exit.frame g.exit.live p3
  have path : Path engine os.profile a.b (versionSizeLog a.b) s (inst1150 u3) := by
    simpa [observe,versionSizeLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append r3))
  have flag : Cc.ae.eval u3.flags = decide (xs = []) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax s.regs.r12 u2.flags) = _
    rw [unsignedCarry,h.loop.cursor,h.start]
    simp only [tail.done]
  have run := Route.block (c := c) path (versionSizeScope e)
  rw [inst1150,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u3.rip + 6 + 1308 = a.b.entry + 2464 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨g.exit.frame,g.exit.live,rfl,g.exit.sp,g.exit.ambient,g.exit.bank⟩,
      g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      h.start,h.loop.cursor⟩,tail,h.loop.cursor⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 1156 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨g.exit.frame,g.exit.live,rfl,g.exit.sp,g.exit.ambient,g.exit.bank⟩,
      g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      h.start,h.loop.cursor⟩,tail,h.loop.cursor⟩

def groupsSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+1381,3,[]⟩,
   ⟨b.entry+1384,3,[]⟩]

theorem groupsSizeScope (e : Loaded l a) : Scoped os.profile a.b (groupsSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1381)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem groupsSize (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1381 cur xs ys q mark 10) :
    ∃ t, Route engine os.profile a.b c ((groupsSizeLog a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .groups) cur (endOf cur xs) q mark ∧
      Window a.b (bytes t.mem) cur (endOf cur xs) xs ys ∧
      t.regs.r12 = endOf cur xs := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 1381 := f.pc
  have r0 := at_inst1381 e f.frame f.live p0
  let u := inst1381 s
  have p1 : u.rip = a.b.entry + 1384 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1384 (s := u) e f.frame f.live p1
  let t := inst1384 u
  have p2 : t.rip = a.b.entry + 1387 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (groupsSizeLog a.b) s t := by
    simpa [observe,groupsSizeLog,p0,p1] using r0.append r1
  exact ⟨_,.block path (groupsSizeScope e),⟨⟨⟨f.frame,f.live,p2,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
    h.start,h.loop.cursor⟩,⟨h.input,h.input.endOf_nat.symm⟩,h.loop.cursor⟩

def sharesSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+1659,3,[]⟩,
   ⟨b.entry+1662,3,[]⟩]

theorem sharesSizeScope (e : Loaded l a) : Scoped os.profile a.b (sharesSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1659)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1662)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sharesSize (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 1659 cur xs ys q mark 51) :
    ∃ t, Route engine os.profile a.b c ((sharesSizeLog a.b).map Observation.step) s t ∧
      FieldAt a t (guardOffset .shares) cur (endOf cur xs) q mark ∧
      Window a.b (bytes t.mem) cur (endOf cur xs) xs ys ∧
      t.regs.r12 = endOf cur xs := by
  have g := h.loop.scan
  have f := g.exit
  have p0 : s.rip = a.b.entry + 1659 := f.pc
  have r0 := at_inst1659 e f.frame f.live p0
  let u := inst1659 s
  have p1 : u.rip = a.b.entry + 1662 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1662 (s := u) e f.frame f.live p1
  let t := inst1662 u
  have p2 : t.rip = a.b.entry + 1665 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (sharesSizeLog a.b) s t := by
    simpa [observe,sharesSizeLog,p0,p1] using r0.append r1
  exact ⟨_,.block path (sharesSizeScope e),⟨⟨⟨f.frame,f.live,p2,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
    h.start,h.loop.cursor⟩,⟨h.input,h.input.endOf_nat.symm⟩,h.loop.cursor⟩

end Quic.OnClientHello.X86_64.Inner
