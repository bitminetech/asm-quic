import Proofs.QuicOnClientHelloARM64KeyCompareSites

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

open Quic.Put24.Contract (Profile)
open Arm64
variable {payload : Wire} {tag : Nat}

def isFirstLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1584,4,[]⟩,
   ⟨b.entry+1588,4,[]⟩]

theorem isFirstScope (e : Loaded l a) : Scoped os.profile a.b (isFirstLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1584)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1588)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem isFirst (e : Loaded l a) (c : Children Arm64.State)
    (h : GroupAt a s 1584 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((isFirstLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if tag = 29 then 1592 else 1616) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := h.code
  have eq : BitVec.ofNat 64 tag = 29#64 ↔ tag = 29 :=
    smallEq (b := 29) h.small (by decide)
  have p0 := f.pc
  have r0 := at_inst1584 (s := s) e f.frame f.live p0
  let u := inst1584 s
  have p1 : u.pc = a.b.entry + 1588 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1588 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (isFirstLog os.profile a.b) s (inst1588 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (tag ≠ 29) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 9) (~~~29#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (isFirstScope e)
  rw [inst1588,flag] at run
  by_cases same : tag = 29
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ tag ≠ 29 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1592 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + 28 = a.b.entry + 1616 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

def firstSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1592,4,[]⟩,
   ⟨b.entry+1596,4,[]⟩]

theorem firstSizeScope (e : Loaded l a) : Scoped os.profile a.b (firstSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1592)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1596)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstSize (e : Loaded l a) (c : Children Arm64.State)
    (h : GroupAt a s 1592 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((firstSizeLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if payload.length = 32 then 1600 else 1652) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := data.size
  have eq : BitVec.ofNat 64 payload.length = 32#64 ↔ payload.length = 32 :=
    smallEq (b := 32) data.bound (by decide)
  have p0 := f.pc
  have r0 := at_inst1592 (s := s) e f.frame f.live p0
  let u := inst1592 s
  have p1 : u.pc = a.b.entry + 1596 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1596 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (firstSizeLog os.profile a.b) s (inst1596 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (payload.length ≠ 32) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~32#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (firstSizeScope e)
  rw [inst1596,flag] at run
  by_cases same : payload.length = 32
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ payload.length ≠ 32 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1600 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + 56 = a.b.entry + 1652 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

def isSecondLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1616,4,[]⟩,
   ⟨b.entry+1620,4,[]⟩]

theorem isSecondScope (e : Loaded l a) : Scoped os.profile a.b (isSecondLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1616)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1620)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem isSecond (e : Loaded l a) (c : Children Arm64.State)
    (h : GroupAt a s 1616 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((isSecondLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if tag = 23 then 1624 else 1652) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := h.code
  have eq : BitVec.ofNat 64 tag = 23#64 ↔ tag = 23 :=
    smallEq (b := 23) h.small (by decide)
  have p0 := f.pc
  have r0 := at_inst1616 (s := s) e f.frame f.live p0
  let u := inst1616 s
  have p1 : u.pc = a.b.entry + 1620 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1620 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (isSecondLog os.profile a.b) s (inst1620 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (tag ≠ 23) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 9) (~~~23#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (isSecondScope e)
  rw [inst1620,flag] at run
  by_cases same : tag = 23
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ tag ≠ 23 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1624 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + 32 = a.b.entry + 1652 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

def preferFirstLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1624,4,[]⟩,
   ⟨b.entry+1628,4,[]⟩]

theorem preferFirstScope (e : Loaded l a) : Scoped os.profile a.b (preferFirstLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1624)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1628)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem preferFirst (e : Loaded l a) (c : Children Arm64.State)
    (h : GroupAt a s 1624 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((preferFirstLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if chosenGroup q = 29 then 1652 else 1632) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := g.group
  have p0 := f.pc
  have r0 := at_inst1624 (s := s) e f.frame f.live p0
  let u := inst1624 s
  have p1 : u.pc = a.b.entry + 1628 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1628 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (preferFirstLog os.profile a.b) s (inst1628 u) := by
    exact r0.append r1
  have flag : ConditionHolds .EQ u.pstate = decide (chosenGroup q = 29) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 26) (~~~29#64) true).2 = _
    rw [cmpEq,value]
    rfl
  have run := Route.block (c := c) path (preferFirstScope e)
  rw [inst1628,flag] at run
  by_cases same : chosenGroup q ≠ 29
  · simp only [decide_eq_true_eq,if_neg same] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1632 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_pos (Classical.byContradiction same)] at run ⊢
    have target : u.pc + 24 = a.b.entry + 1652 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

def secondSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1632,4,[]⟩,
   ⟨b.entry+1636,4,[]⟩]

theorem secondSizeScope (e : Loaded l a) : Scoped os.profile a.b (secondSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1632)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1636)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem secondSize (e : Loaded l a) (c : Children Arm64.State)
    (h : GroupAt a s 1632 cur last payload xs ys q mark tag) :
    ∃ t, Route engine os.profile a.b c ((secondSizeLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t (if payload.length = 65 then 1640 else 1652) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := data.size
  have eq : BitVec.ofNat 64 payload.length = 65#64 ↔ payload.length = 65 :=
    smallEq (b := 65) data.bound (by decide)
  have p0 := f.pc
  have r0 := at_inst1632 (s := s) e f.frame f.live p0
  let u := inst1632 s
  have p1 : u.pc = a.b.entry + 1636 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1636 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (secondSizeLog os.profile a.b) s (inst1636 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (payload.length ≠ 65) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~65#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (secondSizeScope e)
  rw [inst1636,flag] at run
  by_cases same : payload.length = 65
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ payload.length ≠ 65 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1640 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + 16 = a.b.entry + 1652 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,data.input,data.start,data.size,
      data.limit,data.endPtr,data.next,data.bound⟩,h.code,h.small⟩

end Quic.OnClientHello.ARM64.Inner
