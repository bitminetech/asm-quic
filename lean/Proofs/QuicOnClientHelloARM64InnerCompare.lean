import Proofs.QuicOnClientHelloARM64InnerMaskSites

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

open Arm64
open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

def versionCompareLog (b : Buffers) : List Event :=
  [⟨b.entry+1076,4,[]⟩,
   ⟨b.entry+1080,4,[]⟩]

theorem versionCompareScope (e : Loaded l a) : Scoped os.profile a.b (versionCompareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1076)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1080)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionCompare (e : Loaded l a) (c : Children Arm64.State)
    (h : ElementAt a s 1076 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((versionCompareLog a.b).map Observation.step) s t ∧
      ElementAt a t (if n = 772 then 1084 else 988) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = 772#64 ↔ n = 772 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  have r0 := at_inst1076 (s := s) e f.frame f.live p0
  let u := inst1076 s
  have p1 : u.pc = a.b.entry + 1080 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1080 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (versionCompareLog a.b) s (inst1080 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (n ≠ 772) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~772#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (versionCompareScope e)
  rw [inst1080,flag] at run
  by_cases same : n = 772
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 772 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1084 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + (-92) = a.b.entry + 988 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩

def firstGroupCompareLog (b : Buffers) : List Event :=
  [⟨b.entry+1272,4,[]⟩,
   ⟨b.entry+1276,4,[]⟩]

theorem firstGroupCompareScope (e : Loaded l a) : Scoped os.profile a.b (firstGroupCompareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1272)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1276)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstGroupCompare (e : Loaded l a) (c : Children Arm64.State)
    (h : ElementAt a s 1272 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((firstGroupCompareLog a.b).map Observation.step) s t ∧
      ElementAt a t (if n = 29 then 1280 else 1284) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = 29#64 ↔ n = 29 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  have r0 := at_inst1272 (s := s) e f.frame f.live p0
  let u := inst1272 s
  have p1 : u.pc = a.b.entry + 1276 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1276 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (firstGroupCompareLog a.b) s (inst1276 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (n ≠ 29) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~29#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (firstGroupCompareScope e)
  rw [inst1276,flag] at run
  by_cases same : n = 29
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 29 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1280 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + (8) = a.b.entry + 1284 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩

def secondGroupCompareLog (b : Buffers) : List Event :=
  [⟨b.entry+1284,4,[]⟩,
   ⟨b.entry+1288,4,[]⟩]

theorem secondGroupCompareScope (e : Loaded l a) : Scoped os.profile a.b (secondGroupCompareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1284)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1288)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem secondGroupCompare (e : Loaded l a) (c : Children Arm64.State)
    (h : ElementAt a s 1284 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((secondGroupCompareLog a.b).map Observation.step) s t ∧
      ElementAt a t (if n = 23 then 1292 else 1184) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = 23#64 ↔ n = 23 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  have r0 := at_inst1284 (s := s) e f.frame f.live p0
  let u := inst1284 s
  have p1 : u.pc = a.b.entry + 1288 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1288 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (secondGroupCompareLog a.b) s (inst1288 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (n ≠ 23) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~23#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (secondGroupCompareScope e)
  rw [inst1288,flag] at run
  by_cases same : n = 23
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 23 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 1292 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + (-104) = a.b.entry + 1184 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩

end Quic.OnClientHello.ARM64.Inner
