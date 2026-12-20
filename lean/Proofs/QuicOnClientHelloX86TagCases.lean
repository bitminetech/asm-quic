import Proofs.QuicOnClientHelloX86TagLoad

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

theorem cmpEq (a b : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

def tag43Log (b : Buffers) : List Event :=
  [⟨b.entry+1080,4,[]⟩,
   ⟨b.entry+1084,2,[]⟩]

theorem tag43Scope (e : Loaded l a) : Scoped os.profile a.b (tag43Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1080)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1084)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag43 (e : Loaded l a) (c : Children Cpu)
    (h : Tagged a s 1080 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag43Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 43 then 1141 else 1086) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 43 ↔ tag = 43 :=
    smallEq (b := 43) bound (by decide)
  have p0 : s.rip = a.b.entry + 1080 := f.pc
  have r0 := at_inst1080 e f.frame f.live p0
  let u := inst1080 s
  have p1 : u.rip = a.b.entry + 1084 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1084 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag43Log a.b) s (inst1084 u) := by
    simpa [observe,tag43Log,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (tag = 43) := by
    change Cc.e.eval (Flags.sub .q s.regs.r8 43 s.flags) = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag43Scope e)
  rw [inst1084,flag] at run
  by_cases same : tag = 43
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.rip + 2 + 55 = a.b.entry + 1141 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1141) = true :=
      (e.executable _ (e.geometry.site (d := 1141) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.rip + 2 = a.b.entry + 1086 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag10Log (b : Buffers) : List Event :=
  [⟨b.entry+1086,4,[]⟩,
   ⟨b.entry+1090,6,[]⟩]

theorem tag10Scope (e : Loaded l a) : Scoped os.profile a.b (tag10Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1086)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1090)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag10 (e : Loaded l a) (c : Children Cpu)
    (h : Tagged a s 1086 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag10Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 10 then 1381 else 1096) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 10 ↔ tag = 10 :=
    smallEq (b := 10) bound (by decide)
  have p0 : s.rip = a.b.entry + 1086 := f.pc
  have r0 := at_inst1086 e f.frame f.live p0
  let u := inst1086 s
  have p1 : u.rip = a.b.entry + 1090 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1090 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag10Log a.b) s (inst1090 u) := by
    simpa [observe,tag10Log,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (tag = 10) := by
    change Cc.e.eval (Flags.sub .q s.regs.r8 10 s.flags) = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag10Scope e)
  rw [inst1090,flag] at run
  by_cases same : tag = 10
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.rip + 6 + 285 = a.b.entry + 1381 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1381) = true :=
      (e.executable _ (e.geometry.site (d := 1381) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1096 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag51Log (b : Buffers) : List Event :=
  [⟨b.entry+1096,4,[]⟩,
   ⟨b.entry+1100,6,[]⟩]

theorem tag51Scope (e : Loaded l a) : Scoped os.profile a.b (tag51Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1096)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1100)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag51 (e : Loaded l a) (c : Children Cpu)
    (h : Tagged a s 1096 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag51Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 51 then 1659 else 1106) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 51 ↔ tag = 51 :=
    smallEq (b := 51) bound (by decide)
  have p0 : s.rip = a.b.entry + 1096 := f.pc
  have r0 := at_inst1096 e f.frame f.live p0
  let u := inst1096 s
  have p1 : u.rip = a.b.entry + 1100 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1100 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag51Log a.b) s (inst1100 u) := by
    simpa [observe,tag51Log,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (tag = 51) := by
    change Cc.e.eval (Flags.sub .q s.regs.r8 51 s.flags) = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag51Scope e)
  rw [inst1100,flag] at run
  by_cases same : tag = 51
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.rip + 6 + 553 = a.b.entry + 1659 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1659) = true :=
      (e.executable _ (e.geometry.site (d := 1659) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1106 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag13Log (b : Buffers) : List Event :=
  [⟨b.entry+1106,4,[]⟩,
   ⟨b.entry+1110,6,[]⟩]

theorem tag13Scope (e : Loaded l a) : Scoped os.profile a.b (tag13Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1106)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1110)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag13 (e : Loaded l a) (c : Children Cpu)
    (h : Tagged a s 1106 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag13Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 13 then 2111 else 1116) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 13 ↔ tag = 13 :=
    smallEq (b := 13) bound (by decide)
  have p0 : s.rip = a.b.entry + 1106 := f.pc
  have r0 := at_inst1106 e f.frame f.live p0
  let u := inst1106 s
  have p1 : u.rip = a.b.entry + 1110 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1110 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag13Log a.b) s (inst1110 u) := by
    simpa [observe,tag13Log,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (tag = 13) := by
    change Cc.e.eval (Flags.sub .q s.regs.r8 13 s.flags) = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag13Scope e)
  rw [inst1110,flag] at run
  by_cases same : tag = 13
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.rip + 6 + 995 = a.b.entry + 2111 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2111) = true :=
      (e.executable _ (e.geometry.site (d := 2111) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1116 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag16Log (b : Buffers) : List Event :=
  [⟨b.entry+1116,4,[]⟩,
   ⟨b.entry+1120,6,[]⟩]

theorem tag16Scope (e : Loaded l a) : Scoped os.profile a.b (tag16Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1116)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag16 (e : Loaded l a) (c : Children Cpu)
    (h : Tagged a s 1116 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag16Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 16 then 2202 else 1126) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 16 ↔ tag = 16 :=
    smallEq (b := 16) bound (by decide)
  have p0 : s.rip = a.b.entry + 1116 := f.pc
  have r0 := at_inst1116 e f.frame f.live p0
  let u := inst1116 s
  have p1 : u.rip = a.b.entry + 1120 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1120 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag16Log a.b) s (inst1120 u) := by
    simpa [observe,tag16Log,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (tag = 16) := by
    change Cc.e.eval (Flags.sub .q s.regs.r8 16 s.flags) = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag16Scope e)
  rw [inst1120,flag] at run
  by_cases same : tag = 16
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.rip + 6 + 1076 = a.b.entry + 2202 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2202) = true :=
      (e.executable _ (e.geometry.site (d := 2202) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1126 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag57Log (b : Buffers) : List Event :=
  [⟨b.entry+1126,4,[]⟩,
   ⟨b.entry+1130,6,[]⟩]

theorem tag57Scope (e : Loaded l a) : Scoped os.profile a.b (tag57Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1126)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1130)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag57 (e : Loaded l a) (c : Children Cpu)
    (h : Tagged a s 1126 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag57Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 57 then 2282 else 1136) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 57 ↔ tag = 57 :=
    smallEq (b := 57) bound (by decide)
  have p0 : s.rip = a.b.entry + 1126 := f.pc
  have r0 := at_inst1126 e f.frame f.live p0
  let u := inst1126 s
  have p1 : u.rip = a.b.entry + 1130 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1130 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag57Log a.b) s (inst1130 u) := by
    simpa [observe,tag57Log,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (tag = 57) := by
    change Cc.e.eval (Flags.sub .q s.regs.r8 57 s.flags) = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag57Scope e)
  rw [inst1130,flag] at run
  by_cases same : tag = 57
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.rip + 6 + 1146 = a.b.entry + 2282 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2282) = true :=
      (e.executable _ (e.geometry.site (d := 2282) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1136 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

end Quic.OnClientHello.X86_64
