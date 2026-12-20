import Proofs.QuicOnClientHelloX86InnerFitSites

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

structure Checked (a : Invocation os) (s : Cpu) (off : Nat) (cur last : Address)
    (xs ys : Wire) (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s off q mark
  input : Window a.b (bytes s.mem) cur last xs ys
  next : s.regs.rax = cur
  limit : s.regs.r12 = last
  endPtr : s.regs.rcx = last

def versionsFitLog (b : Buffers) : List Event :=
  [⟨b.entry+1219,4,[]⟩,
   ⟨b.entry+1223,3,[]⟩,
   ⟨b.entry+1226,6,[]⟩]

theorem versionsFitScope (e : Loaded l a) : Scoped os.profile a.b (versionsFitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1219)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1223)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1226)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionsFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Cpu)
    (h : ValueAt a s 1219 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((versionsFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked a t 1232 cur last xs ys q mark
       else ScanAt a t 2464 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  have p0 : s.rip = a.b.entry + 1219 := f.pc
  have r0 := at_inst1219 e f.frame f.live p0
  let u := inst1219 s
  have p1 : u.rip = a.b.entry + 1223 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1223 (s := u) e f.frame f.live p1
  let v := inst1223 u
  have p2 : v.rip = a.b.entry + 1226 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1226 (s := v) e f.frame f.live p2
  have path : Path engine os.profile a.b (versionsFitLog a.b) s (inst1226 v) := by
    simpa [observe,versionsFitLog,p0,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.ne.eval v.flags = decide (n ≠ xs.length) := by
    change Cc.ne.eval (Flags.sub .q (s.regs.rax+s.regs.rdx) s.regs.r12 u.flags) = _
    rw [different,h.next,h.value,h.limit]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (versionsFitScope e)
  rw [inst1226,flag] at run
  by_cases exactSize : n = xs.length
  · simp only [decide_eq_true_eq,if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at run ⊢
    have target : v.rip + 6 = a.b.entry + 1232 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    refine ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,?_⟩
    change s.regs.rax+s.regs.rdx = last
    rw [h.next,h.value,eq.mpr exactSize]
  · simp only [decide_eq_true_eq,if_neg exactSize,if_pos exactSize] at run ⊢
    have target : v.rip + 6 + 1232 = a.b.entry + 2464 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩⟩

def groupsFitLog (b : Buffers) : List Event :=
  [⟨b.entry+1489,4,[]⟩,
   ⟨b.entry+1493,3,[]⟩,
   ⟨b.entry+1496,6,[]⟩]

theorem groupsFitScope (e : Loaded l a) : Scoped os.profile a.b (groupsFitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1489)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1493)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1496)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem groupsFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Cpu)
    (h : ValueAt a s 1489 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((groupsFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked a t 1502 cur last xs ys q mark
       else ScanAt a t 2464 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  have p0 : s.rip = a.b.entry + 1489 := f.pc
  have r0 := at_inst1489 e f.frame f.live p0
  let u := inst1489 s
  have p1 : u.rip = a.b.entry + 1493 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1493 (s := u) e f.frame f.live p1
  let v := inst1493 u
  have p2 : v.rip = a.b.entry + 1496 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1496 (s := v) e f.frame f.live p2
  have path : Path engine os.profile a.b (groupsFitLog a.b) s (inst1496 v) := by
    simpa [observe,groupsFitLog,p0,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.ne.eval v.flags = decide (n ≠ xs.length) := by
    change Cc.ne.eval (Flags.sub .q (s.regs.rax+s.regs.rdx) s.regs.r12 u.flags) = _
    rw [different,h.next,h.value,h.limit]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (groupsFitScope e)
  rw [inst1496,flag] at run
  by_cases exactSize : n = xs.length
  · simp only [decide_eq_true_eq,if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at run ⊢
    have target : v.rip + 6 = a.b.entry + 1502 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    refine ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,?_⟩
    change s.regs.rax+s.regs.rdx = last
    rw [h.next,h.value,eq.mpr exactSize]
  · simp only [decide_eq_true_eq,if_neg exactSize,if_pos exactSize] at run ⊢
    have target : v.rip + 6 + 962 = a.b.entry + 2464 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩⟩

def sharesFitLog (b : Buffers) : List Event :=
  [⟨b.entry+1767,4,[]⟩,
   ⟨b.entry+1771,3,[]⟩,
   ⟨b.entry+1774,6,[]⟩]

theorem sharesFitScope (e : Loaded l a) : Scoped os.profile a.b (sharesFitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1767)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1771)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1774)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sharesFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Cpu)
    (h : ValueAt a s 1767 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((sharesFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked a t 1780 cur last xs ys q mark
       else ScanAt a t 2464 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  have p0 : s.rip = a.b.entry + 1767 := f.pc
  have r0 := at_inst1767 e f.frame f.live p0
  let u := inst1767 s
  have p1 : u.rip = a.b.entry + 1771 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1771 (s := u) e f.frame f.live p1
  let v := inst1771 u
  have p2 : v.rip = a.b.entry + 1774 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1774 (s := v) e f.frame f.live p2
  have path : Path engine os.profile a.b (sharesFitLog a.b) s (inst1774 v) := by
    simpa [observe,sharesFitLog,p0,p1,p2] using r0.append (r1.append r2)
  have flag : Cc.ne.eval v.flags = decide (n ≠ xs.length) := by
    change Cc.ne.eval (Flags.sub .q (s.regs.rax+s.regs.rdx) s.regs.r12 u.flags) = _
    rw [different,h.next,h.value,h.limit]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (sharesFitScope e)
  rw [inst1774,flag] at run
  by_cases exactSize : n = xs.length
  · simp only [decide_eq_true_eq,if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at run ⊢
    have target : v.rip + 6 = a.b.entry + 1780 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    refine ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.next,h.limit,?_⟩
    change s.regs.rax+s.regs.rdx = last
    rw [h.next,h.value,eq.mpr exactSize]
  · simp only [decide_eq_true_eq,if_neg exactSize,if_pos exactSize] at run ⊢
    have target : v.rip + 6 + 684 = a.b.entry + 2464 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2464) = true :=
      (e.executable _ (e.geometry.site (d := 2464) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩⟩

end Quic.OnClientHello.X86_64.Inner
