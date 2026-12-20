import Proofs.QuicOnEEARM64PayloadSites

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

theorem cmpLS (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have lt := unsignedBelow x y
  have ne := cmpNE x y
  have hi : ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 =
      ((!ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2) &&
      ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2) := by
    simp [ConditionHolds]
  change (!ConditionHolds .HI _) = _
  rw [hi,lt,ne]
  have eq : x ≠ y ↔ x.toNat ≠ y.toNat := not_congr BitVec.toNat_inj.symm
  simp only [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.and_eq_false_iff,Bool.not_eq_false']
  omega

theorem unsignedHi (x y : Address) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have h := cmpLS x y
  change (!ConditionHolds .HI _) = _ at h
  rw [← Bool.not_not (ConditionHolds .HI _),h]
  apply Bool.eq_iff_iff.mpr
  simp

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {xs : Wire} {tag n : Nat}

def fitLog (b : Buffers) : List Event :=
  [⟨b.entry+308,4,[]⟩,
   ⟨b.entry+312,4,[]⟩,
   ⟨b.entry+316,4,[]⟩]

theorem fitScope (e : Loaded l a) : Scoped os.profile a.b (fitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fitPayload (e : Loaded l a) (c : Children Arm64.State)
    (h : ValueAt a s 308 cur xs q mark n) (key : TagAt s tag) :
    ∃ t, Route engine os.profile a.b c ((fitLog a.b).map Observation.step) s t ∧
      ValueAt a t (if xs.length < n then 484 else 320) cur xs q mark n ∧
      TagAt t tag := by
  have g := h.scan
  have f := g.exit
  have count : (BitVec.ofNat 64 n).toNat = n := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have p0 : s.pc = a.b.entry + 308 := f.pc
  have r0 := at_inst308 (s := s) e f.frame f.live p0
  let u1 := inst308 s
  have p1 : u1.pc = a.b.entry + 312 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst312 (s := u1) e f.frame f.live p1
  let u2 := inst312 u1
  have p2 : u2.pc = a.b.entry + 316 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst316 (s := u2) e f.frame f.live p2
  have path : Path engine os.profile a.b (fitLog a.b) s (inst316 u2) := by
    exact r0.append (r1.append (r2))
  have flag : ConditionHolds .HI u2.pstate = decide (xs.length < n) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 1) (~~~(reg s 22-reg s 0)) true).2 = _
    rw [unsignedHi,g.limit,h.next,h.value,h.input.remaining,count]
  have run := Route.block (c := c) path (fitScope e)
  rw [inst316,flag] at run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u2.pc + 168 = a.b.entry + 484 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.input,h.next,h.value,h.bound⟩,key⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 320 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.flags,g.params⟩,h.input,h.next,h.value,h.bound⟩,key⟩

end Quic.OnEE.ARM64
