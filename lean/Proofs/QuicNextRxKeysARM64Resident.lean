import Expected.QuicNextRxKeysARM64Outcome
import Proofs.QuicInstallKeysARM64Bridge
import Proofs.QuicNextRxKeysARM64Restore
namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS}


structure Resident (base : Address) (s t : State) : Prop where
  sp : t.sp = inner s
  live : t.status = .Running
  owner : reg t 19 = reg s 19
  keep : Retained s.mem t.mem
  slots : ∀ i < 96, t.mem.cells (offset (stack s) i) = (saves s 6).cells (offset (stack s) i)
  cells : ∀ a, clear s a → t.mem.cells a = s.mem.cells a

structure First (base : Address) (s t : State) : Prop extends Resident base s t where
  pc : t.pc = expandPC base
  link : reg t 30 = base+80
  params : Quic.ExpandLabel.ARM64.pointers t = expand (pointers base s) s.mem.read8
  frame : Outside (bottom s) 1680 s.mem.read8 t.mem.read8

structure Middle (base : Address) (s t : State) : Prop extends Resident base s t where
  pc : t.pc = base+80
  stage : Staged (bottom s) 1680 (pointers base s) s.mem.read8 t.mem.read8

structure Second (base : Address) (s t : State) : Prop extends Resident base s t where
  pc : t.pc = childPC base
  link : reg t 30 = base+92
  params : Quic.DeriveKeys.ARM64.pointers (childPC base) t = derive (pointers base s)
  stage : Staged (bottom s) 1680 (pointers base s) s.mem.read8 t.mem.read8

structure Returned (base : Address) (s t : State) : Prop extends Resident base s t where
  pc : t.pc = base+92
  result : reg t 0 = reg s 19+1944
  progress : Derived (bottom s) 1680 (pointers base s) s.mem.read8 t.mem.read8

theorem bottomNat (e : Entry base s) : (bottom s).toNat = s.sp.toNat-1680 :=
  Quic.ExpandLabel.ARM64.minusNat _ _ e.room

theorem off (e : Entry base s) : free s a ↔ ¬within (bottom s) 1680 a := by
  unfold free within
  rw [bottomNat e]
  have := e.room
  omega

theorem Resident.image (r : Resident base s t) (e : Entry base s) :
    HasImage base t.mem :=
  keptImage e (fun a h g => r.cells a ⟨h,g⟩)

theorem innerNat (e : Entry base s) : (inner s).toNat = s.sp.toNat-176 :=
  Quic.ExpandLabel.ARM64.minusNat s.sp 176 (by have := e.room;omega)

theorem innerAligned (e : Entry base s) : inner s &&& 15#64 = 0#64 := by
  have h : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using e.aligned
  have aligned := congrArg BitVec.toNat h
  rw [BitVec.toNat_and] at aligned
  change s.sp.toNat &&& (2^4-1) = 0 at aligned
  rw [Nat.and_two_pow_sub_one_eq_mod] at aligned
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,innerNat e]
  change (s.sp.toNat-176) &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := e.room
  omega

theorem tmpSpan (e : Entry base s) (n : Nat) (h : n ≤ 1504) :
    Quic.ExpandLabel.Span (inner s - BitVec.ofNat 64 n) n (inner s) 32 := by
  have room := e.room
  have pos := innerNat e
  have bound := s.sp.isLt
  have eq := Quic.ExpandLabel.ARM64.minusNat (inner s) n (by omega)
  refine ⟨by omega,?_⟩
  unfold within
  intros
  omega

theorem smaller (e : Entry base s) (a : Address) (h : within (inner s-1408) 1408 a) :
    within (bottom s) 1680 a := by
  have room := e.room
  have pos := innerNat e
  have eq := Quic.ExpandLabel.ARM64.minusNat (inner s) 1408 (by omega)
  unfold within at *
  rw [bottomNat e]
  change (inner s-1408).toNat = _ at eq
  omega

theorem wordRead (m : Memory) (p : Address) : m.read64 p = Quic.CrxTouches.Registered.read64 m.read8 p := by
  unfold Memory.read64 Quic.CrxTouches.Registered.read64
  simp only [show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  change i < 64 at hi
  simp only [Nat.sub_sub, show 8+8=16 by decide, show 8+16=24 by decide,
    show 8+24=32 by decide, show 8+32=40 by decide, show 8+40=48 by decide,
    show 8+48=56 by decide]
  have bands : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨
      (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨
      (48 ≤ i ∧ i < 56) ∨ 56 ≤ i := by omega
  rcases bands with h | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | ⟨lo, hi'⟩ |
      ⟨lo, hi'⟩ | ⟨lo, hi'⟩ | lo <;>
    simp (disch := omega) only [if_pos, if_neg, decide_eq_true, decide_eq_false,
      BitVec.getLsbD_of_ge, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
      Bool.not_true, Bool.not_false]


end Quic.NextRxKeys.ARM64
