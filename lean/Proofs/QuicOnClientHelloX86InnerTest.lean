import Proofs.QuicOnClientHelloX86InnerTestSites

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

open Quic.OnEE (word_read)

variable {cur last mark : Address} {xs ys : Wire} {q : Offers}

def versionsTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1237,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+1242,6,[]⟩]

theorem versionsTestScope (e : Loaded l a) : Scoped os.profile a.b (versionsTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 1237) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1242)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionsTest (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s 1237 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((versionsTestLog os.profile a.b).map Observation.step) s t ∧
      EntriesAt a t (if xs = [] then 823 else 1248) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have addr : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [f.sp];rfl
  have savedEnd : s.mem.readSize .q (s.regs.rsp+16) = last := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact h.endPtr
  have r0 := at_inst1237 (s := s) e f.frame f.live p0
  let u := inst1237 s
  have p1 : u.rip = a.b.entry + 1242 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1242 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (versionsTestLog os.profile a.b) s (inst1242 u) := by
    simpa [observe,versionsTestLog,Ea.addr,Ea.offset,Regs.get,p0,p1,← addr] using r0.append r1
  have flag : Cc.ae.eval u.flags = decide (xs = []) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags) = _
    rw [unsignedCarry,h.next,savedEnd]
    simp only [h.input.done]
  have run := Route.block (c := c) path (versionsTestScope e)
  rw [inst1242,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.rip + 6 + (-425) = a.b.entry + 823 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+823) = true :=
      (e.executable _ (e.geometry.site (d := 823) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1248 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩

def groupsTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1507,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+1512,6,[]⟩]

theorem groupsTestScope (e : Loaded l a) : Scoped os.profile a.b (groupsTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 1507) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1512)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem groupsTest (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s 1507 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((groupsTestLog os.profile a.b).map Observation.step) s t ∧
      EntriesAt a t (if xs = [] then 823 else 1518) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have addr : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [f.sp];rfl
  have savedEnd : s.mem.readSize .q (s.regs.rsp+16) = last := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact h.endPtr
  have r0 := at_inst1507 (s := s) e f.frame f.live p0
  let u := inst1507 s
  have p1 : u.rip = a.b.entry + 1512 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1512 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (groupsTestLog os.profile a.b) s (inst1512 u) := by
    simpa [observe,groupsTestLog,Ea.addr,Ea.offset,Regs.get,p0,p1,← addr] using r0.append r1
  have flag : Cc.ae.eval u.flags = decide (xs = []) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags) = _
    rw [unsignedCarry,h.next,savedEnd]
    simp only [h.input.done]
  have run := Route.block (c := c) path (groupsTestScope e)
  rw [inst1512,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.rip + 6 + (-695) = a.b.entry + 823 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+823) = true :=
      (e.executable _ (e.geometry.site (d := 823) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1518 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩

def sharesTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1785,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+1790,6,[]⟩]

theorem sharesTestScope (e : Loaded l a) : Scoped os.profile a.b (sharesTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 1785) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 1790)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sharesTest (e : Loaded l a) (c : Children Cpu)
    (h : EntriesAt a s 1785 cur last xs ys q mark) :
    ∃ t, Route engine os.profile a.b c ((sharesTestLog os.profile a.b).map Observation.step) s t ∧
      EntriesAt a t (if xs = [] then 823 else 1796) cur last xs ys q mark := by
  have g := h.scan
  have f := g.exit
  have p0 := f.pc
  have addr : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [f.sp];rfl
  have savedEnd : s.mem.readSize .q (s.regs.rsp+16) = last := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact h.endPtr
  have r0 := at_inst1785 (s := s) e f.frame f.live p0
  let u := inst1785 s
  have p1 : u.rip = a.b.entry + 1790 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1790 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (sharesTestLog os.profile a.b) s (inst1790 u) := by
    simpa [observe,sharesTestLog,Ea.addr,Ea.offset,Regs.get,p0,p1,← addr] using r0.append r1
  have flag : Cc.ae.eval u.flags = decide (xs = []) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags) = _
    rw [unsignedCarry,h.next,savedEnd]
    simp only [h.input.done]
  have run := Route.block (c := c) path (sharesTestScope e)
  rw [inst1790,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.rip + 6 + (-973) = a.b.entry + 823 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+823) = true :=
      (e.executable _ (e.geometry.site (d := 823) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1796 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,h.endPtr⟩

end Quic.OnClientHello.X86_64.Inner
