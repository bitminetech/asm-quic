import Proofs.QuicTPReadARM64Scale

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def udpBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+576,4,[]⟩,
   ⟨b.entry+580,4,[]⟩]

theorem udpBoundScope (e : Loaded l a) : Scoped os.profile a.b (udpBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 580)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkUdpBound (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 576 cur wire q) (next : reg s 26 = last)
    (val : reg s 1 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((udpBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if n.val < 1200 then 1204 else 584) cur wire q ∧
      reg t 26 = last ∧ reg t 1 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep0 e h.frame h.live p0
  let u1 := boundOp0 s
  have p1 : u1.pc = a.b.entry + 580 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep1 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (udpBoundLog a.b) s (boundOp1 u1) := by
    have steps := r0.append r1
    exact steps
  have flag : ConditionHolds .CC u1.pstate = decide (n.val < 1200) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 1) (~~~1200#64) true).2 = _
    rw [unsignedBelow,val,number_nat]
    rfl
  have run := Route.block (c := c) path (udpBoundScope e)
  unfold boundOp1 at run
  rw [flag] at run
  by_cases reject : n.val < 1200
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.pc + 624 = a.b.entry + 1204 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.pc + 4 = a.b.entry + 584 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩

def streamsBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+648,4,[]⟩,
   ⟨b.entry+652,4,[]⟩,
   ⟨b.entry+656,4,[]⟩]

theorem streamsBoundScope (e : Loaded l a) : Scoped os.profile a.b (streamsBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 648)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 652)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 656)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkStreamsBound (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 648 cur wire q) (next : reg s 26 = last)
    (val : reg s 1 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((streamsBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 2^60 < n.val then 1204 else 660) cur wire q ∧
      reg t 26 = last ∧ reg t 1 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep2 e h.frame h.live p0
  let u1 := boundOp2 s
  have p1 : u1.pc = a.b.entry + 652 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep3 (s := u1) e h.frame h.live p1
  let u2 := boundOp3 u1
  have p2 : u2.pc = a.b.entry + 656 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := boundOpStep4 (s := u2) e h.frame h.live p2
  have path : Path engine os.profile a.b (streamsBoundLog a.b) s (boundOp4 u2) := by
    have steps := r0.append (r1.append r2)
    exact steps
  have flag : ConditionHolds .HI u2.pstate = decide (2^60 < n.val) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 1) (~~~1152921504606846976#64) true).2 = _
    rw [cmpHI,val,number_nat]
    rfl
  have run := Route.block (c := c) path (streamsBoundScope e)
  unfold boundOp4 at run
  rw [flag] at run
  by_cases reject : 2^60 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u2.pc + 548 = a.b.entry + 1204 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 660 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩

def uniStreamsBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+676,4,[]⟩,
   ⟨b.entry+680,4,[]⟩,
   ⟨b.entry+684,4,[]⟩]

theorem uniStreamsBoundScope (e : Loaded l a) : Scoped os.profile a.b (uniStreamsBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 676)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 680)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 684)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkUniStreamsBound (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 676 cur wire q) (next : reg s 26 = last)
    (val : reg s 1 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((uniStreamsBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 2^60 < n.val then 1204 else 688) cur wire q ∧
      reg t 26 = last ∧ reg t 1 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep5 e h.frame h.live p0
  let u1 := boundOp5 s
  have p1 : u1.pc = a.b.entry + 680 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep6 (s := u1) e h.frame h.live p1
  let u2 := boundOp6 u1
  have p2 : u2.pc = a.b.entry + 684 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := boundOpStep7 (s := u2) e h.frame h.live p2
  have path : Path engine os.profile a.b (uniStreamsBoundLog a.b) s (boundOp7 u2) := by
    have steps := r0.append (r1.append r2)
    exact steps
  have flag : ConditionHolds .HI u2.pstate = decide (2^60 < n.val) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 1) (~~~1152921504606846976#64) true).2 = _
    rw [cmpHI,val,number_nat]
    rfl
  have run := Route.block (c := c) path (uniStreamsBoundScope e)
  unfold boundOp7 at run
  rw [flag] at run
  by_cases reject : 2^60 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u2.pc + 520 = a.b.entry + 1204 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 688 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩

def exponentBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+700,4,[]⟩,
   ⟨b.entry+704,4,[]⟩]

theorem exponentBoundScope (e : Loaded l a) : Scoped os.profile a.b (exponentBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 700)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 704)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkExponentBound (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 700 cur wire q) (next : reg s 26 = last)
    (val : reg s 1 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((exponentBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1204 else 708) cur wire q ∧
      reg t 26 = last ∧ reg t 1 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep8 e h.frame h.live p0
  let u1 := boundOp8 s
  have p1 : u1.pc = a.b.entry + 704 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep9 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (exponentBoundLog a.b) s (boundOp9 u1) := by
    have steps := r0.append r1
    exact steps
  have flag : ConditionHolds .HI u1.pstate = decide (20 < n.val) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 1) (~~~20#64) true).2 = _
    rw [cmpHI,val,number_nat]
    rfl
  have run := Route.block (c := c) path (exponentBoundScope e)
  unfold boundOp9 at run
  rw [flag] at run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.pc + 500 = a.b.entry + 1204 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.pc + 4 = a.b.entry + 708 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩

def delayBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+724,4,[]⟩,
   ⟨b.entry+728,4,[]⟩]

theorem delayBoundScope (e : Loaded l a) : Scoped os.profile a.b (delayBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 724)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 728)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkDelayBound (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 724 cur wire q) (next : reg s 26 = last)
    (val : reg s 1 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((delayBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 16384 ≤ n.val then 1204 else 732) cur wire q ∧
      reg t 26 = last ∧ reg t 1 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep10 e h.frame h.live p0
  let u1 := boundOp10 s
  have p1 : u1.pc = a.b.entry + 728 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep11 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (delayBoundLog a.b) s (boundOp11 u1) := by
    have steps := r0.append r1
    exact steps
  have flag : ConditionHolds .CS u1.pstate = decide (16384 ≤ n.val) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 1) (~~~16384#64) true).2 = _
    rw [unsignedCarry,val,number_nat]
    rfl
  have run := Route.block (c := c) path (delayBoundScope e)
  unfold boundOp11 at run
  rw [flag] at run
  by_cases reject : 16384 ≤ n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.pc + 476 = a.b.entry + 1204 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.pc + 4 = a.b.entry + 732 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩

def cidLimitBoundLog (b : Buffers) : List Event :=
  [⟨b.entry+756,4,[]⟩,
   ⟨b.entry+760,4,[]⟩]

theorem cidLimitBoundScope (e : Loaded l a) : Scoped os.profile a.b (cidLimitBoundLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 756)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 760)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkCidLimitBound (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 756 cur wire q) (next : reg s 26 = last)
    (val : reg s 1 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((cidLimitBoundLog a.b).map Observation.step) s t ∧
      LoopAt a t (if n.val < 2 then 1204 else 764) cur wire q ∧
      reg t 26 = last ∧ reg t 1 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := boundOpStep12 e h.frame h.live p0
  let u1 := boundOp12 s
  have p1 : u1.pc = a.b.entry + 760 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := boundOpStep13 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (cidLimitBoundLog a.b) s (boundOp13 u1) := by
    have steps := r0.append r1
    exact steps
  have flag : ConditionHolds .CC u1.pstate = decide (n.val < 2) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 1) (~~~2#64) true).2 = _
    rw [unsignedBelow,val,number_nat]
    rfl
  have run := Route.block (c := c) path (cidLimitBoundScope e)
  unfold boundOp13 at run
  rw [flag] at run
  by_cases reject : n.val < 2
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.pc + 444 = a.b.entry + 1204 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.pc + 4 = a.b.entry + 764 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩

end Quic.TPRead.ARM64
