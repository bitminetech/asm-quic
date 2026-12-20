import Proofs.QuicOnEETag
import Proofs.QuicOnEEX86DispatchSites

namespace Quic.OnEE.X86_64
open X86
open Quic.Baseline Quic.OnEE.Registered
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
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {tag : Nat}

def protocolTagLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+397,6,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+403,2,[]⟩]

theorem protocolTagScope (e : Loaded l a) : Scoped os.profile a.b (protocolTagLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 397)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8))
      (show reads os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inr (.inl (g.frameRead (d := 8) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 403)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem protocolTag (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 397 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((protocolTagLog os.profile a.b).map Observation.step) s t ∧
      PayloadAt a t (if tag ≠ 16 then 481 else 405) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 16 ↔ tag = 16 :=
    smallEq (b := 16) bound (by decide)
  have p0 : s.rip = a.b.entry + 397 := f.pc
  have r0 := at_inst397 e f.frame f.live p0
  let u := inst397 s
  have p1 : u.rip = a.b.entry + 403 := by
    change s.rip + 6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst403 (s := u) e f.frame f.live p1
  have addr : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [f.sp];rfl
  have key : s.mem.readSize .q (s.regs.rsp+8) = BitVec.ofNat 64 tag := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 8) (by cases os <;> decide))]
    exact h.key
  have path : Path engine os.profile a.b (protocolTagLog os.profile a.b) s (inst403 u) := by
    unfold protocolTagLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (tag ≠ 16) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 16 s.flags) = _
    rw [different,key]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (protocolTagScope e)
  rw [inst403,flag] at run
  by_cases other : tag ≠ 16
  · simp only [decide_eq_true_eq,if_pos other] at run ⊢
    have target : u.rip + 2 + (76) = a.b.entry + 481 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+481) = true :=
      (e.executable _ (e.geometry.site (d := 481) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩
  · simp only [decide_eq_true_eq,if_neg other] at run ⊢
    have target : u.rip + 2 = a.b.entry + 405 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩

def protocolSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+405,4,[]⟩,
   ⟨b.entry+409,6,[]⟩]

theorem protocolSizeScope (e : Loaded l a) : Scoped os.profile a.b (protocolSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 405)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 409)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem protocolSize (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 405 cur payload xs q mark tag) :
    ∃ t, Route engine os.profile a.b c ((protocolSizeLog a.b).map Observation.step) s t ∧
      PayloadAt a t (if payload.length ≠ 9 then 555 else 415) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 payload.length = 9 ↔ payload.length = 9 :=
    smallEq (b := 9) h.bound (by decide)
  have p0 : s.rip = a.b.entry + 405 := f.pc
  have r0 := at_inst405 e f.frame f.live p0
  let u := inst405 s
  have p1 : u.rip = a.b.entry + 409 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst409 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (protocolSizeLog a.b) s (inst409 u) := by
    simpa [observe,protocolSizeLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (payload.length ≠ 9) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 9 s.flags) = _
    rw [different,h.size]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (protocolSizeScope e)
  rw [inst409,flag] at run
  by_cases other : payload.length ≠ 9
  · simp only [decide_eq_true_eq,if_pos other] at run ⊢
    have target : u.rip + 6 + (140) = a.b.entry + 555 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+555) = true :=
      (e.executable _ (e.geometry.site (d := 555) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩
  · simp only [decide_eq_true_eq,if_neg other] at run ⊢
    have target : u.rip + 6 = a.b.entry + 415 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩

def parametersTagLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+481,6,[(.read,cell p b 8,8)]⟩,
   ⟨b.entry+487,6,[]⟩]

theorem parametersTagScope (e : Loaded l a) : Scoped os.profile a.b (parametersTagLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 481)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 8,8))
      (show reads os.profile a.b (cell os.profile a.b 8) 8 from
        .inr (.inr (.inl (g.frameRead (d := 8) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 487)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem parametersTag (e : Loaded l a) (c : Children Cpu)
    (h : PayloadAt a s 481 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((parametersTagLog os.profile a.b).map Observation.step) s t ∧
      PayloadAt a t (if tag ≠ 57 then 145 else 493) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 57 ↔ tag = 57 :=
    smallEq (b := 57) bound (by decide)
  have p0 : s.rip = a.b.entry + 481 := f.pc
  have r0 := at_inst481 e f.frame f.live p0
  let u := inst481 s
  have p1 : u.rip = a.b.entry + 487 := by
    change s.rip + 6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst487 (s := u) e f.frame f.live p1
  have addr : s.regs.rsp+8 = cell os.profile a.b 8 := by rw [f.sp];rfl
  have key : s.mem.readSize .q (s.regs.rsp+8) = BitVec.ofNat 64 tag := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 8) (by cases os <;> decide))]
    exact h.key
  have path : Path engine os.profile a.b (parametersTagLog os.profile a.b) s (inst487 u) := by
    unfold parametersTagLog
    rw [← addr]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (tag ≠ 57) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 57 s.flags) = _
    rw [different,key]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (parametersTagScope e)
  rw [inst487,flag] at run
  by_cases other : tag ≠ 57
  · simp only [decide_eq_true_eq,if_pos other] at run ⊢
    have target : u.rip + 6 + (-348) = a.b.entry + 145 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+145) = true :=
      (e.executable _ (e.geometry.site (d := 145) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩
  · simp only [decide_eq_true_eq,if_neg other] at run ⊢
    have target : u.rip + 6 = a.b.entry + 493 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.direction,g.params⟩,h.loop.input,h.loop.cursor⟩,
      h.input,h.start,h.last,h.size,h.key,h.bound⟩

end Quic.OnEE.X86_64
