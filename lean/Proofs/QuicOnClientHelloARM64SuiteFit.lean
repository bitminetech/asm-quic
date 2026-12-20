import Proofs.QuicOnClientHelloAddressing
import Proofs.QuicOnClientHelloARM64SuiteSites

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

def fitLog (b : Buffers) : List Event :=
  [⟨b.entry+296,4,[]⟩,
   ⟨b.entry+300,4,[]⟩,
   ⟨b.entry+304,4,[]⟩]

theorem fitScope (e : Loaded l a) : Scoped os.profile a.b (fitLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem fitSuites (e : Loaded l a) (room : a.b.lengthRoom) (c : Children Arm64.State)
    {xs : Wire} {n : Nat} (h : SuiteLengthAt a s xs 296)
    (value : reg s 1 = (BitVec.ofNat 64 n)) (bound : n < 65536) :
    ∃ t, Route engine os.profile a.b c ((fitLog a.b).map Observation.step) s t ∧
      SuiteLengthAt a t xs (if xs.length < n then 1972 else 308) ∧
      reg t 21 = (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) := by
  have f := h.exit
  have p0 : s.pc = a.b.entry + 296 := f.pc
  have r0 := at_inst296 (s := s) e f.frame f.live p0
  let u1 := inst296 s
  have p1 : u1.pc = a.b.entry + 300 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst300 (s := u1) e f.frame f.live p1
  let u2 := inst300 u1
  have p2 : u2.pc = a.b.entry + 304 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst304 (s := u2) e f.frame f.live p2
  have path : Path engine os.profile a.b (fitLog a.b) s (inst304 u2) := by
    exact r0.append (r1.append (r2))
  have flag : ConditionHolds .HI u2.pstate = decide (xs.length < n) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 0 + reg s 1) (~~~reg s 22) true).2 = _
    rw [unsignedHi,h.limit,h.next,value]
    simp only [h.tail.pastEnd room bound]
  have computed : reg s 0 + reg s 1 = (a.b.start+2+32+1+2 + BitVec.ofNat 64 n) := by
    rw [h.next,value]
  have run := Route.block (c := c) path (fitScope e)
  rw [inst304,flag] at run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at run ⊢
    have target : u2.pc + 1668 = a.b.entry + 1972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.tail,
      h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩,computed⟩
  · simp only [decide_eq_true_eq,if_neg large] at run ⊢
    have target : u2.pc + 4 = a.b.entry + 308 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.tail,
      h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩,computed⟩

end Quic.OnClientHello.ARM64
