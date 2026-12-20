import Proofs.QuicOnEEARM64Error

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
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

theorem unsignedCarry (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have ha := a.isLt
  have hb := b.isLt
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem unsignedBelow (x y : Address) :
    ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat < y.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 x (~~~y) true).2) = _
  rw [unsignedCarry]
  by_cases lt : x.toNat < y.toNat
  · simp [lt,show ¬ y.toNat ≤ x.toNat by omega]
  · simp [lt,show y.toNat ≤ x.toNat by omega]

def guardLog (b : Buffers) : List Event :=
  [⟨b.entry+40,4,[]⟩,
   ⟨b.entry+44,4,[]⟩,
   ⟨b.entry+48,4,[]⟩,
   ⟨b.entry+52,4,[]⟩]

theorem guardScope (e : Loaded l a) : Scoped os.profile a.b (guardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 40)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 48)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Header (a : Invocation os) (s : Arm64.State) (off : Nat) : Prop where
  exit : ExitAt a s off
  slots : Installed os.profile a.b (bytes a.initial.mem) (bytes s.mem) (initialSlots a.initial)
  conn : reg s 19 = a.b.connection
  start : reg s 0 = a.b.start
  stop : reg s 1 = a.b.stop
  limit : reg s 22 = a.b.stop
  work : reg s 28 = a.b.work
  flags : reg s 23 = 0

def enterLog (p : Profile) (b : Buffers) :=
  (firstEvent b :: initLog p b) ++ guardLog b

theorem enter (e : Loaded l a) (c : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b c ((enterLog os.profile a.b).map Observation.step) a.initial t ∧
      Header a t (if a.b.input.size < 2 then 484 else 56) := by
  have len : (a.b.stop-a.b.start).toNat = a.b.input.size :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr e.geometry.ordered)
  obtain ⟨s,init,f,m,sp,p0,conn,start,stop,limit,work,flags,live,amb⟩ := prologue e c
  let u := inst40 s
  have r0 := at_inst40 e f live p0
  have p1 : u.pc = a.b.entry + 44 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst44 (s := u) e f live p1
  have forward : ConditionHolds .CC u.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 1) (~~~reg s 0) true).2 = _
    rw [unsignedBelow,stop,start,decide_eq_false (Nat.not_lt.mpr e.geometry.ordered)]
  let v := {u with pc := u.pc+4}
  rw [inst44,forward,if_neg (by decide)] at r1
  have p2 : v.pc = a.b.entry + 48 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst48 (s := v) e f live p2
  let w := inst48 v
  have p3 : w.pc = a.b.entry + 52 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst52 (s := w) e f live p3
  have path : Path engine os.profile a.b (guardLog a.b) s (inst52 w) :=
    r0.append (r1.append (r2.append r3))
  have flag : ConditionHolds .CC w.pstate = decide (a.b.input.size < 2) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 1-reg s 0) (~~~2#64) true).2 = _
    rw [unsignedBelow,stop,start,len];rfl
  have run := init.append (.block path (guardScope e))
  rw [inst52,flag] at run
  by_cases short : a.b.input.size < 2
  · simp only [decide_eq_true_eq,if_pos short] at run ⊢
    have target : w.pc + 432 = a.b.entry + 484 := by
      rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,sp,amb,⟨m.value⟩⟩,m,conn,start,stop,limit,work,flags⟩⟩
  · simp only [decide_eq_true_eq,if_neg short] at run ⊢
    have target : w.pc + 4 = a.b.entry + 56 := by
      rw [p3,BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f,live,rfl,sp,amb,⟨m.value⟩⟩,m,conn,start,stop,limit,work,flags⟩⟩

end Quic.OnEE.ARM64
