import Proofs.QuicOnClientHelloX86PrefixByte

namespace Quic.OnClientHello.X86_64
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
open Quic.OnEE (word_read)

variable {cur mask : Address} {xs : Wire}

def methodsLog (b : Buffers) : List Event :=
  [⟨b.entry+522,3,[]⟩,
   ⟨b.entry+525,3,[]⟩,
   ⟨b.entry+528,3,[]⟩,
   ⟨b.entry+531,6,[]⟩]

theorem methodsScope (e : Loaded l a) : Scoped os.profile a.b (methodsLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 522)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 525)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 528)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 531)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardMethods (e : Loaded l a) (c : Children Cpu)
    (h : SuiteAt a s cur cur [] xs mask 522) :
    ∃ t, Route engine os.profile a.b c ((methodsLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if xs = [] then 2464 else 537) ∧ t.regs.rdi = cur := by
  have tail := h.window.empty
  have p0 := h.exit.pc
  have r0 := at_inst522 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst522 s
  have p1 : u1.rip = a.b.entry + 525 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst525 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst525 u1
  have p2 : u2.rip = a.b.entry + 528 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst528 (s := u2) e h.exit.frame h.exit.live p2
  let u3 := inst528 u2
  have p3 : u3.rip = a.b.entry + 531 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst531 (s := u3) e h.exit.frame h.exit.live p3
  have path : Path engine os.profile a.b (methodsLog a.b) s (inst531 u3) := by
    simpa [observe,methodsLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append r3))
  have flag : Cc.ae.eval u3.flags = decide (xs = []) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r12 s.regs.r13 u2.flags) = _
    rw [unsignedCarry,h.limit,h.bound]
    simp only [tail.atEnd]
  have run := Route.block (c := c) path (methodsScope e)
  rw [inst531,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u3.rip + 6 + 1927 = a.b.entry + 2464 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.cursor⟩,h.bound⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 537 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.cursor⟩,h.bound⟩

def methodLog (b : Buffers) : List Event :=
  [⟨b.entry+610,3,[]⟩,
   ⟨b.entry+613,3,[]⟩,
   ⟨b.entry+616,3,[]⟩,
   ⟨b.entry+619,6,[]⟩]

theorem methodScope (e : Loaded l a) : Scoped os.profile a.b (methodLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 610)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 613)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 616)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 619)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem guardMethod (e : Loaded l a) (c : Children Cpu)
    (h : PrefixAt a s cur mask xs 610) :
    ∃ t, Route engine os.profile a.b c ((methodLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if xs = [] then 2464 else 625) ∧ t.regs.rdi = cur := by
  have tail := h.tail
  have p0 := h.exit.pc
  have r0 := at_inst610 (s := s) e h.exit.frame h.exit.live p0
  let u1 := inst610 s
  have p1 : u1.rip = a.b.entry + 613 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst613 (s := u1) e h.exit.frame h.exit.live p1
  let u2 := inst613 u1
  have p2 : u2.rip = a.b.entry + 616 := by
    change u1.rip + 3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst616 (s := u2) e h.exit.frame h.exit.live p2
  let u3 := inst616 u2
  have p3 : u3.rip = a.b.entry + 619 := by
    change u2.rip + 3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst619 (s := u3) e h.exit.frame h.exit.live p3
  have path : Path engine os.profile a.b (methodLog a.b) s (inst619 u3) := by
    simpa [observe,methodLog,p0,p1,p2,p3] using r0.append (r1.append (r2.append r3))
  have flag : Cc.ae.eval u3.flags = decide (xs = []) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax s.regs.r13 u2.flags) = _
    rw [unsignedCarry,h.limit,h.next]
    simp only [tail.atEnd]
  have run := Route.block (c := c) path (methodScope e)
  rw [inst619,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u3.rip + 6 + 1839 = a.b.entry + 2464 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩,h.next⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u3.rip + 6 = a.b.entry + 625 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.next⟩,h.next⟩

end Quic.OnClientHello.X86_64
