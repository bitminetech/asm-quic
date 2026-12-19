import Proofs.QuicTPReadARM64CIDBoundSites
import Proofs.QuicTPReadIdentity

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

def originalSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+780,4,[]⟩,
   ⟨b.entry+784,4,[]⟩]

theorem originalSizeScope (e : Loaded l a) : Scoped os.profile a.b (originalSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 780)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 784)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem originalSizeCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 780 cur wire q) (next : reg s 26 = last)
    (val : reg s 25 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((originalSizeLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1204 else 788) cur wire q ∧
      reg t 26 = last ∧ reg t 25 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := cidOpStep0 e h.frame h.live p0
  let u1 := cidOp0 s
  have p1 : u1.pc = a.b.entry + 784 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := cidOpStep1 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (originalSizeLog a.b) s (cidOp1 u1) := by
    have steps := r0.append r1
    exact steps
  have flag : ConditionHolds .HI u1.pstate = decide (20 < n.val) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 25) (~~~20#64) true).2 = _
    rw [cmpHI,val,number_nat]
    rfl
  have run := Route.block (c := c) path (originalSizeScope e)
  unfold cidOp1 at run
  rw [flag] at run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.pc + 420 = a.b.entry + 1204 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.pc + 4 = a.b.entry + 788 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩


def initialSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+900,4,[]⟩,
   ⟨b.entry+904,4,[]⟩]

theorem initialSizeScope (e : Loaded l a) : Scoped os.profile a.b (initialSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 900)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 904)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem initialSizeCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 900 cur wire q) (next : reg s 26 = last)
    (val : reg s 25 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((initialSizeLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1204 else 908) cur wire q ∧
      reg t 26 = last ∧ reg t 25 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := cidOpStep2 e h.frame h.live p0
  let u1 := cidOp2 s
  have p1 : u1.pc = a.b.entry + 904 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := cidOpStep3 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (initialSizeLog a.b) s (cidOp3 u1) := by
    have steps := r0.append r1
    exact steps
  have flag : ConditionHolds .HI u1.pstate = decide (20 < n.val) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 25) (~~~20#64) true).2 = _
    rw [cmpHI,val,number_nat]
    rfl
  have run := Route.block (c := c) path (initialSizeScope e)
  unfold cidOp3 at run
  rw [flag] at run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.pc + 300 = a.b.entry + 1204 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.pc + 4 = a.b.entry + 908 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩


def retrySizeLog (b : Buffers) : List Event :=
  [⟨b.entry+988,4,[]⟩,
   ⟨b.entry+992,4,[]⟩]

theorem retrySizeScope (e : Loaded l a) : Scoped os.profile a.b (retrySizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 988)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 992)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retrySizeCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 988 cur wire q) (next : reg s 26 = last)
    (val : reg s 25 = (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine os.profile a.b c ((retrySizeLog a.b).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1204 else 996) cur wire q ∧
      reg t 26 = last ∧ reg t 25 = (BitVec.ofNat 64 n.val) := by
  have p0 := h.pc
  have r0 := cidOpStep4 e h.frame h.live p0
  let u1 := cidOp4 s
  have p1 : u1.pc = a.b.entry + 992 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := cidOpStep5 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (retrySizeLog a.b) s (cidOp5 u1) := by
    have steps := r0.append r1
    exact steps
  have flag : ConditionHolds .HI u1.pstate = decide (20 < n.val) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 25) (~~~20#64) true).2 = _
    rw [cmpHI,val,number_nat]
    rfl
  have run := Route.block (c := c) path (retrySizeScope e)
  unfold cidOp5 at run
  rw [flag] at run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.pc + 212 = a.b.entry + 1204 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.pc + 4 = a.b.entry + 996 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,next,val⟩

end Quic.TPRead.ARM64
