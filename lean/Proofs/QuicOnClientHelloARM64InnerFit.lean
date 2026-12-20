import Proofs.QuicOnClientHelloARM64InnerFitSites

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

open Arm64

structure Checked (a : Invocation os) (s : Arm64.State) (off : Nat) (cur last : Address)
    (xs ys : Wire) (q : Offers) (mark : Address) : Prop where
  scan : ScanAt a s off q mark
  input : Window a.b (bytes s.mem) cur last xs ys
  next : reg s 0 = cur
  limit : reg s 21 = last
  endPtr : reg s 25 = last

def versionsFitLog (b : Buffers) : List Event :=
  [⟨b.entry+976,4,[]⟩,
   ⟨b.entry+980,4,[]⟩,
   ⟨b.entry+984,4,[]⟩]

theorem versionsFitScope (e : Loaded l a) : Scoped os.profile a.b (versionsFitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 976)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 980)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 984)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionsFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Arm64.State)
    (h : ValueAt a s 976 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((versionsFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked a t 988 cur last xs ys q mark
       else ScanAt a t 1972 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  have p0 : s.pc = a.b.entry + 976 := f.pc
  have r0 := at_inst976 e f.frame f.live p0
  let u := inst976 s
  have p1 : u.pc = a.b.entry + 980 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst980 (s := u) e f.frame f.live p1
  let v := inst980 u
  have p2 : v.pc = a.b.entry + 984 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst984 (s := v) e f.frame f.live p2
  have path : Path engine os.profile a.b (versionsFitLog a.b) s (inst984 v) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .NE v.pstate = decide (n ≠ xs.length) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 0 + reg s 1) (~~~reg s 21) true).2 = _
    rw [cmpNE,h.next,h.value,h.limit]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (versionsFitScope e)
  rw [inst984,flag] at run
  by_cases exactSize : n = xs.length
  · simp only [decide_eq_true_eq,if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at run ⊢
    have target : v.pc + 4 = a.b.entry + 988 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    refine ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,?_⟩
    change reg s 0 + reg s 1 = last
    rw [h.next,h.value,eq.mpr exactSize]
  · simp only [decide_eq_true_eq,if_neg exactSize,if_pos exactSize] at run ⊢
    have target : v.pc + 988 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩

def groupsFitLog (b : Buffers) : List Event :=
  [⟨b.entry+1172,4,[]⟩,
   ⟨b.entry+1176,4,[]⟩,
   ⟨b.entry+1180,4,[]⟩]

theorem groupsFitScope (e : Loaded l a) : Scoped os.profile a.b (groupsFitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1172)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1176)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1180)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem groupsFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Arm64.State)
    (h : ValueAt a s 1172 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((groupsFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked a t 1184 cur last xs ys q mark
       else ScanAt a t 1972 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  have p0 : s.pc = a.b.entry + 1172 := f.pc
  have r0 := at_inst1172 e f.frame f.live p0
  let u := inst1172 s
  have p1 : u.pc = a.b.entry + 1176 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1176 (s := u) e f.frame f.live p1
  let v := inst1176 u
  have p2 : v.pc = a.b.entry + 1180 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1180 (s := v) e f.frame f.live p2
  have path : Path engine os.profile a.b (groupsFitLog a.b) s (inst1180 v) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .NE v.pstate = decide (n ≠ xs.length) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 0 + reg s 1) (~~~reg s 21) true).2 = _
    rw [cmpNE,h.next,h.value,h.limit]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (groupsFitScope e)
  rw [inst1180,flag] at run
  by_cases exactSize : n = xs.length
  · simp only [decide_eq_true_eq,if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at run ⊢
    have target : v.pc + 4 = a.b.entry + 1184 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    refine ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,?_⟩
    change reg s 0 + reg s 1 = last
    rw [h.next,h.value,eq.mpr exactSize]
  · simp only [decide_eq_true_eq,if_neg exactSize,if_pos exactSize] at run ⊢
    have target : v.pc + 792 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩

def sharesFitLog (b : Buffers) : List Event :=
  [⟨b.entry+1380,4,[]⟩,
   ⟨b.entry+1384,4,[]⟩,
   ⟨b.entry+1388,4,[]⟩]

theorem sharesFitScope (e : Loaded l a) : Scoped os.profile a.b (sharesFitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1380)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1384)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1388)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sharesFit (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Arm64.State)
    (h : ValueAt a s 1380 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((sharesFitLog a.b).map Observation.step) s t ∧
      (if n = xs.length then Checked a t 1392 cur last xs ys q mark
       else ScanAt a t 1972 q mark) := by
  have g := h.scan
  have f := g.exit
  have eq := h.input.matches room h.bound
  have p0 : s.pc = a.b.entry + 1380 := f.pc
  have r0 := at_inst1380 e f.frame f.live p0
  let u := inst1380 s
  have p1 : u.pc = a.b.entry + 1384 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1384 (s := u) e f.frame f.live p1
  let v := inst1384 u
  have p2 : v.pc = a.b.entry + 1388 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst1388 (s := v) e f.frame f.live p2
  have path : Path engine os.profile a.b (sharesFitLog a.b) s (inst1388 v) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .NE v.pstate = decide (n ≠ xs.length) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 0 + reg s 1) (~~~reg s 21) true).2 = _
    rw [cmpNE,h.next,h.value,h.limit]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (sharesFitScope e)
  rw [inst1388,flag] at run
  by_cases exactSize : n = xs.length
  · simp only [decide_eq_true_eq,if_pos exactSize,if_neg (show ¬ n ≠ xs.length from fun bad => bad exactSize)] at run ⊢
    have target : v.pc + 4 = a.b.entry + 1392 := by
      rw [p2,BitVec.add_assoc];rfl
    rw [target] at run
    refine ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.next,h.limit,?_⟩
    change reg s 0 + reg s 1 = last
    rw [h.next,h.value,eq.mpr exactSize]
  · simp only [decide_eq_true_eq,if_neg exactSize,if_pos exactSize] at run ⊢
    have target : v.pc + 584 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩⟩

end Quic.OnClientHello.ARM64.Inner
