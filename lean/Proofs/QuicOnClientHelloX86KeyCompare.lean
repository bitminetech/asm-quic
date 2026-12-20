import Proofs.QuicOnClientHelloX86KeyCompareSites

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

open Quic.Put24.Contract (Profile)
variable {payload : Wire} {tag : Nat}

def isFirstLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2041,4,[]⟩,
   ⟨b.entry+2045,2,[]⟩]

theorem isFirstScope (e : Loaded l a) : Scoped os.profile a.b (isFirstLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2041)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2045)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem isFirst (e : Loaded l a) (c : Children Cpu)
    (h : GroupAt a s 2041 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((isFirstLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if tag = 29 then 2047 else 2069) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := h.code
  have eq : BitVec.ofNat 64 tag = 29 ↔ tag = 29 :=
    smallEq (b := 29) h.small (by decide)
  have p0 := f.pc
  have r0 := at_inst2041 (s := s) e f.frame f.live p0
  let u := inst2041 s
  have p1 : u.rip = a.b.entry + 2045 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2045 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (isFirstLog os.profile a.b) s (inst2045 u) := by
    simpa [observe,isFirstLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (tag ≠ 29) := by
    change Cc.ne.eval (Flags.sub .q s.regs.r8 29 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (isFirstScope e)
  rw [inst2045,flag] at run
  by_cases same : tag = 29
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ tag ≠ 29 from fun bad => bad same)] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2047 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 2 + 22 = a.b.entry + 2069 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2069) = true :=
      (e.executable _ (e.geometry.site (d := 2069) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

def firstSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2047,4,[]⟩,
   ⟨b.entry+2051,2,[]⟩]

theorem firstSizeScope (e : Loaded l a) : Scoped os.profile a.b (firstSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2047)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2051)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstSize (e : Loaded l a) (c : Children Cpu)
    (h : GroupAt a s 2047 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((firstSizeLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if payload.length = 32 then 2053 else 2103) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := data.size
  have eq : BitVec.ofNat 64 payload.length = 32 ↔ payload.length = 32 :=
    smallEq (b := 32) data.bound (by decide)
  have p0 := f.pc
  have r0 := at_inst2047 (s := s) e f.frame f.live p0
  let u := inst2047 s
  have p1 : u.rip = a.b.entry + 2051 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2051 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (firstSizeLog os.profile a.b) s (inst2051 u) := by
    simpa [observe,firstSizeLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (payload.length ≠ 32) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 32 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (firstSizeScope e)
  rw [inst2051,flag] at run
  by_cases same : payload.length = 32
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ payload.length ≠ 32 from fun bad => bad same)] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2053 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 2 + 50 = a.b.entry + 2103 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2103) = true :=
      (e.executable _ (e.geometry.site (d := 2103) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

def isSecondLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2069,4,[]⟩,
   ⟨b.entry+2073,2,[]⟩]

theorem isSecondScope (e : Loaded l a) : Scoped os.profile a.b (isSecondLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2069)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2073)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem isSecond (e : Loaded l a) (c : Children Cpu)
    (h : GroupAt a s 2069 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((isSecondLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if tag = 23 then 2075 else 2103) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := h.code
  have eq : BitVec.ofNat 64 tag = 23 ↔ tag = 23 :=
    smallEq (b := 23) h.small (by decide)
  have p0 := f.pc
  have r0 := at_inst2069 (s := s) e f.frame f.live p0
  let u := inst2069 s
  have p1 : u.rip = a.b.entry + 2073 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2073 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (isSecondLog os.profile a.b) s (inst2073 u) := by
    simpa [observe,isSecondLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (tag ≠ 23) := by
    change Cc.ne.eval (Flags.sub .q s.regs.r8 23 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (isSecondScope e)
  rw [inst2073,flag] at run
  by_cases same : tag = 23
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ tag ≠ 23 from fun bad => bad same)] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2075 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 2 + 28 = a.b.entry + 2103 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2103) = true :=
      (e.executable _ (e.geometry.site (d := 2103) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

def preferFirstLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2075,6,[(.read,cell p b 24,8)]⟩,
   ⟨b.entry+2081,2,[]⟩]

theorem preferFirstScope (e : Loaded l a) : Scoped os.profile a.b (preferFirstLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 2075) (d := 24) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 2081)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem preferFirst (e : Loaded l a) (c : Children Cpu)
    (h : GroupAt a s 2075 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((preferFirstLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if chosenGroup q = 29 then 2103 else 2083) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have addr : s.regs.rsp+24 = cell os.profile a.b 24 := by rw [f.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+24) = chosenGroup q := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 24) (by cases os <;> decide))]
    exact g.group
  have p0 := f.pc
  have r0 := at_inst2075 (s := s) e f.frame f.live p0
  let u := inst2075 s
  have p1 : u.rip = a.b.entry + 2081 := by
    change s.rip + 6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2081 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (preferFirstLog os.profile a.b) s (inst2081 u) := by
    simpa [observe,preferFirstLog,p0,p1,Ea.addr,Ea.offset,Regs.get,← addr] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (chosenGroup q = 29) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+24)) 29 s.flags) = _
    rw [cmpEq,value]
  have run := Route.block (c := c) path (preferFirstScope e)
  rw [inst2081,flag] at run
  by_cases same : chosenGroup q ≠ 29
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2083 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_pos (Classical.byContradiction same)] at run ⊢
    have target : u.rip + 2 + 20 = a.b.entry + 2103 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2103) = true :=
      (e.executable _ (e.geometry.site (d := 2103) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

def secondSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+2083,4,[]⟩,
   ⟨b.entry+2087,2,[]⟩]

theorem secondSizeScope (e : Loaded l a) : Scoped os.profile a.b (secondSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 2083)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 2087)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem secondSize (e : Loaded l a) (c : Children Cpu)
    (h : GroupAt a s 2083 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((secondSizeLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if payload.length = 65 then 2089 else 2103) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := data.size
  have eq : BitVec.ofNat 64 payload.length = 65 ↔ payload.length = 65 :=
    smallEq (b := 65) data.bound (by decide)
  have p0 := f.pc
  have r0 := at_inst2083 (s := s) e f.frame f.live p0
  let u := inst2083 s
  have p1 : u.rip = a.b.entry + 2087 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst2087 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (secondSizeLog os.profile a.b) s (inst2087 u) := by
    simpa [observe,secondSizeLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (payload.length ≠ 65) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 65 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (secondSizeScope e)
  rw [inst2087,flag] at run
  by_cases same : payload.length = 65
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ payload.length ≠ 65 from fun bad => bad same)] at run ⊢
    have target : u.rip + 2 = a.b.entry + 2089 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 2 + 14 = a.b.entry + 2103 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2103) = true :=
      (e.executable _ (e.geometry.site (d := 2103) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

end Quic.OnClientHello.X86_64.Inner
