import Proofs.QuicOnClientHelloX86InnerMaskSites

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

def versionCompareLog (b : Buffers) : List Event :=
  [⟨b.entry+1358,7,[]⟩,
   ⟨b.entry+1365,6,[]⟩]

theorem versionCompareScope (e : Loaded l a) : Scoped os.profile a.b (versionCompareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1358)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1365)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem versionCompare (e : Loaded l a) (c : Children Cpu)
    (h : ElementAt a s 1358 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((versionCompareLog a.b).map Observation.step) s t ∧
      ElementAt a t (if n = 772 then 1371 else 1237) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = (772 : Address) ↔ n = 772 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  have r0 := at_inst1358 (s := s) e f.frame f.live p0
  let u := inst1358 s
  have p1 : u.rip = a.b.entry + 1365 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1365 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (versionCompareLog a.b) s (inst1365 u) := by
    simpa [observe,versionCompareLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (n ≠ 772) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 772 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (versionCompareScope e)
  rw [inst1365,flag] at run
  by_cases same : n = 772
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 772 from fun bad => bad same)] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1371 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 6 + (-134) = a.b.entry + 1237 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1237) = true :=
      (e.executable _ (e.geometry.site (d := 1237) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩

def firstGroupCompareLog (b : Buffers) : List Event :=
  [⟨b.entry+1628,4,[]⟩,
   ⟨b.entry+1632,2,[]⟩]

theorem firstGroupCompareScope (e : Loaded l a) : Scoped os.profile a.b (firstGroupCompareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1628)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1632)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstGroupCompare (e : Loaded l a) (c : Children Cpu)
    (h : ElementAt a s 1628 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((firstGroupCompareLog a.b).map Observation.step) s t ∧
      ElementAt a t (if n = 29 then 1634 else 1639) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = (29 : Address) ↔ n = 29 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  have r0 := at_inst1628 (s := s) e f.frame f.live p0
  let u := inst1628 s
  have p1 : u.rip = a.b.entry + 1632 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1632 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (firstGroupCompareLog a.b) s (inst1632 u) := by
    simpa [observe,firstGroupCompareLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (n ≠ 29) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 29 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (firstGroupCompareScope e)
  rw [inst1632,flag] at run
  by_cases same : n = 29
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 29 from fun bad => bad same)] at run ⊢
    have target : u.rip + 2 = a.b.entry + 1634 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 2 + (5) = a.b.entry + 1639 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1639) = true :=
      (e.executable _ (e.geometry.site (d := 1639) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩

def secondGroupCompareLog (b : Buffers) : List Event :=
  [⟨b.entry+1639,4,[]⟩,
   ⟨b.entry+1643,6,[]⟩]

theorem secondGroupCompareScope (e : Loaded l a) : Scoped os.profile a.b (secondGroupCompareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1639)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1643)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem secondGroupCompare (e : Loaded l a) (c : Children Cpu)
    (h : ElementAt a s 1639 cur last xs ys q mark n) :
    ∃ t, Route engine os.profile a.b c ((secondGroupCompareLog a.b).map Observation.step) s t ∧
      ElementAt a t (if n = 23 then 1649 else 1507) cur last xs ys q mark n := by
  have g := h.val.scan
  have f := g.exit
  have value := h.val.value
  have bound := h.val.bound
  have eq : BitVec.ofNat 64 n = (23 : Address) ↔ n = 23 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := f.pc
  have r0 := at_inst1639 (s := s) e f.frame f.live p0
  let u := inst1639 s
  have p1 : u.rip = a.b.entry + 1643 := by
    change s.rip + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1643 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (secondGroupCompareLog a.b) s (inst1643 u) := by
    simpa [observe,secondGroupCompareLog,p0,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (n ≠ 23) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rdx 23 s.flags) = _
    rw [different,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (secondGroupCompareScope e)
  rw [inst1643,flag] at run
  by_cases same : n = 23
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 23 from fun bad => bad same)] at run ⊢
    have target : u.rip + 6 = a.b.entry + 1649 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.rip + 6 + (-142) = a.b.entry + 1507 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1507) = true :=
      (e.executable _ (e.geometry.site (d := 1507) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,g.conn,g.limit,
      g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.val.input,h.val.next,value,bound,h.val.limit⟩,h.endPtr⟩

end Quic.OnClientHello.X86_64.Inner
