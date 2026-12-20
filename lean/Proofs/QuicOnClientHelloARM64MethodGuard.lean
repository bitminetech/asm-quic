import Proofs.QuicOnClientHelloARM64PrefixByte

namespace Quic.OnClientHello.ARM64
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
open Quic.OnEE (word_read)

open Arm64

variable {cur mask : Address} {xs : Wire}

def methodsLog (b : Buffers) : List Event :=
  [⟨b.entry+420,4,[]⟩,
   ⟨b.entry+424,4,[]⟩,
   ⟨b.entry+428,4,[]⟩,
   ⟨b.entry+432,4,[]⟩]

theorem methodsScope (e : Loaded l a) : Scoped os.profile a.b (methodsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardMethods (e : Loaded l a) (c : Children Arm64.State)
    (h : SuiteAt a s cur cur [] xs mask 420) :
    ∃ t, Route engine os.profile a.b c ((methodsLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if xs = [] then 1972 else 436) := by
  have tail := h.window.empty
  have p0 := h.exit.pc
  have r0 := at_inst420 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst420 s
  have p1 : u1.pc = a.b.entry + 424 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst424 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst424 u1
  have p2 : u2.pc = a.b.entry + 428 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst428 (s := u2) e h.exit.frame h.exit.live p2
  let u3 := inst428 u2
  have p3 : u3.pc = a.b.entry + 432 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst432 (s := u3) e h.exit.frame h.exit.live p3
  have path : Path engine os.profile a.b (methodsLog a.b) s (inst432 u3) := by
    exact r0.append (r1.append (r2.append r3))
  have flag : ConditionHolds .CS u3.pstate = decide (xs = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 21) (~~~reg s 22) true).2 = _
    rw [unsignedCarry,h.limit,h.bound]
    simp only [tail.atEnd]
  have run := Route.block (c := c) path (methodsScope e)
  rw [inst432,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u3.pc + 1540 = a.b.entry + 1972 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.bound⟩⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u3.pc + 4 = a.b.entry + 436 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.bound⟩⟩

def methodLog (b : Buffers) : List Event :=
  [⟨b.entry+496,4,[]⟩,
   ⟨b.entry+500,4,[]⟩,
   ⟨b.entry+504,4,[]⟩]

theorem methodScope (e : Loaded l a) : Scoped os.profile a.b (methodLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 496)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 500)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardMethod (e : Loaded l a) (c : Children Arm64.State)
    (h : PrefixAt a s cur mask xs 496) :
    ∃ t, Route engine os.profile a.b c ((methodLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if xs = [] then 1972 else 508) := by
  have tail := h.tail
  have p0 := h.exit.pc
  have r0 := at_inst496 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst496 s
  have p1 : u1.pc = a.b.entry + 500 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst500 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst500 u1
  have p2 : u2.pc = a.b.entry + 504 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst504 (s := u2) e h.exit.frame h.exit.live p2
  have path : Path engine os.profile a.b (methodLog a.b) s (inst504 u2) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .CS u2.pstate = decide (xs = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 0) (~~~reg s 22) true).2 = _
    rw [unsignedCarry,h.limit,h.next]
    simp only [tail.atEnd]
  have run := Route.block (c := c) path (methodScope e)
  rw [inst504,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u2.pc + 1468 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 508 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩⟩

end Quic.OnClientHello.ARM64
