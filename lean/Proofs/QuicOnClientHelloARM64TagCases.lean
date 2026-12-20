import Proofs.QuicOnClientHelloARM64TagLoad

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

open Arm64

theorem cmpEq (x y : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
  have := x.isLt
  have := y.isLt
  omega

def tag43Log (b : Buffers) : List Event :=
  [⟨b.entry+860,4,[]⟩,
   ⟨b.entry+864,4,[]⟩]

theorem tag43Scope (e : Loaded l a) : Scoped os.profile a.b (tag43Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 860)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 864)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag43 (e : Loaded l a) (c : Children Arm64.State)
    (h : Tagged a s 860 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag43Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 43 then 912 else 868) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 43 ↔ tag = 43 :=
    smallEq (b := 43) bound (by decide)
  have p0 : s.pc = a.b.entry + 860 := f.pc
  have r0 := at_inst860 e f.frame f.live p0
  let u := inst860 s
  have p1 : u.pc = a.b.entry + 864 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst864 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag43Log a.b) s (inst864 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (tag = 43) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 10) (~~~43#64) true).2 = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag43Scope e)
  rw [inst864,flag] at run
  by_cases same : tag = 43
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.pc + 48 = a.b.entry + 912 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.pc + 4 = a.b.entry + 868 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag10Log (b : Buffers) : List Event :=
  [⟨b.entry+868,4,[]⟩,
   ⟨b.entry+872,4,[]⟩]

theorem tag10Scope (e : Loaded l a) : Scoped os.profile a.b (tag10Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 868)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 872)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag10 (e : Loaded l a) (c : Children Arm64.State)
    (h : Tagged a s 868 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag10Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 10 then 1092 else 876) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 10 ↔ tag = 10 :=
    smallEq (b := 10) bound (by decide)
  have p0 : s.pc = a.b.entry + 868 := f.pc
  have r0 := at_inst868 e f.frame f.live p0
  let u := inst868 s
  have p1 : u.pc = a.b.entry + 872 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst872 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag10Log a.b) s (inst872 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (tag = 10) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 10) (~~~10#64) true).2 = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag10Scope e)
  rw [inst872,flag] at run
  by_cases same : tag = 10
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.pc + 220 = a.b.entry + 1092 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.pc + 4 = a.b.entry + 876 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag51Log (b : Buffers) : List Event :=
  [⟨b.entry+876,4,[]⟩,
   ⟨b.entry+880,4,[]⟩]

theorem tag51Scope (e : Loaded l a) : Scoped os.profile a.b (tag51Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 876)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 880)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag51 (e : Loaded l a) (c : Children Arm64.State)
    (h : Tagged a s 876 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag51Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 51 then 1300 else 884) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 51 ↔ tag = 51 :=
    smallEq (b := 51) bound (by decide)
  have p0 : s.pc = a.b.entry + 876 := f.pc
  have r0 := at_inst876 e f.frame f.live p0
  let u := inst876 s
  have p1 : u.pc = a.b.entry + 880 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst880 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag51Log a.b) s (inst880 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (tag = 51) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 10) (~~~51#64) true).2 = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag51Scope e)
  rw [inst880,flag] at run
  by_cases same : tag = 51
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.pc + 420 = a.b.entry + 1300 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.pc + 4 = a.b.entry + 884 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag13Log (b : Buffers) : List Event :=
  [⟨b.entry+884,4,[]⟩,
   ⟨b.entry+888,4,[]⟩]

theorem tag13Scope (e : Loaded l a) : Scoped os.profile a.b (tag13Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 884)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 888)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag13 (e : Loaded l a) (c : Children Arm64.State)
    (h : Tagged a s 884 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag13Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 13 then 1660 else 892) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 13 ↔ tag = 13 :=
    smallEq (b := 13) bound (by decide)
  have p0 : s.pc = a.b.entry + 884 := f.pc
  have r0 := at_inst884 e f.frame f.live p0
  let u := inst884 s
  have p1 : u.pc = a.b.entry + 888 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst888 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag13Log a.b) s (inst888 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (tag = 13) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 10) (~~~13#64) true).2 = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag13Scope e)
  rw [inst888,flag] at run
  by_cases same : tag = 13
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.pc + 772 = a.b.entry + 1660 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.pc + 4 = a.b.entry + 892 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag16Log (b : Buffers) : List Event :=
  [⟨b.entry+892,4,[]⟩,
   ⟨b.entry+896,4,[]⟩]

theorem tag16Scope (e : Loaded l a) : Scoped os.profile a.b (tag16Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 892)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 896)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag16 (e : Loaded l a) (c : Children Arm64.State)
    (h : Tagged a s 892 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag16Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 16 then 1760 else 900) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 16 ↔ tag = 16 :=
    smallEq (b := 16) bound (by decide)
  have p0 : s.pc = a.b.entry + 892 := f.pc
  have r0 := at_inst892 e f.frame f.live p0
  let u := inst892 s
  have p1 : u.pc = a.b.entry + 896 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst896 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag16Log a.b) s (inst896 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (tag = 16) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 10) (~~~16#64) true).2 = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag16Scope e)
  rw [inst896,flag] at run
  by_cases same : tag = 16
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.pc + 864 = a.b.entry + 1760 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.pc + 4 = a.b.entry + 900 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

def tag57Log (b : Buffers) : List Event :=
  [⟨b.entry+900,4,[]⟩,
   ⟨b.entry+904,4,[]⟩]

theorem tag57Scope (e : Loaded l a) : Scoped os.profile a.b (tag57Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 900)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 904)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tag57 (e : Loaded l a) (c : Children Arm64.State)
    (h : Tagged a s 900 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((tag57Log a.b).map Observation.step) s t ∧
      Tagged a t (if tag = 57 then 1852 else 908) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 57 ↔ tag = 57 :=
    smallEq (b := 57) bound (by decide)
  have p0 : s.pc = a.b.entry + 900 := f.pc
  have r0 := at_inst900 e f.frame f.live p0
  let u := inst900 s
  have p1 : u.pc = a.b.entry + 904 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst904 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (tag57Log a.b) s (inst904 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (tag = 57) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 10) (~~~57#64) true).2 = _
    rw [cmpEq,h.code]
    exact decide_eq_decide.mpr eq
  have run := Route.block (c := c) path (tag57Scope e)
  rw [inst904,flag] at run
  by_cases same : tag = 57
  · simp only [decide_eq_true_eq,if_pos same] at run ⊢
    have target : u.pc + 948 = a.b.entry + 1852 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.pc + 4 = a.b.entry + 908 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
      v.loop.input,v.loop.cursor⟩,v.input,v.start,v.last,v.size,v.key,v.bound⟩,h.code⟩

end Quic.OnClientHello.ARM64
