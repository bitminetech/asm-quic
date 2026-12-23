import Expected.QuicHpCoreARM64Grants
import Proofs.QuicHpCoreARM64Ops
import Proofs.QuicCopyARM64

namespace Quic.HpCore.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}

theorem prefixPath (e : Entry os base s) :
    Path (win os) base s (prefixLog base s.sp) (saving base s 6) :=
  (firstPair e).trans ((save2 e).trans ((save3 e).trans ((save4 e).trans
    ((save5 e).trans (save6 e)))))

structure Local (s : State) (m : Memory) : Prop where
  stable : Stable s m
  unchanged : ∀ a, stackFree s a → m.cells a = s.mem.cells a

theorem initial (e : Entry os base s) : Local s (saves s 6) := by
  have r : Retained s.mem (saves s 6) := (prefixPath e).keeps
  refine ⟨⟨r,fun _ _ => rfl⟩,?_⟩
  intro a sep
  apply savedAway s 6 (by decide)
  rintro i hi rfl
  exact slotBusy e hi sep

abbrev spot (s : State) (i : Nat) := atByte (bottom s) i

theorem Entry.low (e : Entry os base s) : (bottom s).toNat = s.sp.toNat - 1616 :=
  minusNat s.sp 1616 e.room

theorem Entry.off (e : Entry os base s) : stackFree s a ↔ ¬ within (bottom s) 1616 a := by
  have := e.room
  rw [stackFree,within,e.low]
  omega

theorem Entry.stack (e : Entry os base s) : Stack (bottom s) 1616 := by
  have := e.room
  have := spMod e
  constructor <;> rw [e.low] <;> omega

theorem Local.code (h : Local s m) (e : Entry os base s) : HasImage (win os) base m :=
  h.stable.code e


theorem Entry.stageNat (e : Entry os base s) : (staging s).toNat = s.sp.toNat-192 :=
  minusNat _ 192 (by have := e.room; omega)

theorem Entry.grant (e : Entry os base s) (i : Nat) (fit : i + 8 ≤ 96) :
    s.mem.canWrite (staging s + BitVec.ofNat 64 i) 8 = true := by
  have grant := e.stackWrite (1424+i) 8 (by omega)
  unfold offset at grant
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, show s.sp-1616 + BitVec.ofNat 64 1424 = staging s by
    unfold staging; bv_omega] at grant
  exact grant

theorem Local.write (f : Local s m) (e : Entry os base s) (v : Address) (i : Nat) (fit : i+8 ≤ 96) :
    Local s (m.write64 (staging s + BitVec.ofNat 64 i) v) := by
  have unchanged (p : Address) (away : stackFree s p ∨ s.sp.toNat-96 ≤ p.toNat) :
      (m.write64 (staging s + BitVec.ofNat 64 i) v).cells p = m.cells p := by
    apply write64_outside
    intro j hj eq
    have h := congrArg BitVec.toNat eq
    have := e.room
    have lim := s.sp.isLt
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at h
    have pos := e.stageNat
    change p.toNat = (offset (staging s) (i+j)).toNat at h
    rw [offsetNat _ _ (by omega)] at h
    unfold stackFree at away
    omega
  constructor
  · refine ⟨?_,?_⟩
    · exact store64 f.stable.keep
    · intro p hp
      exact (unchanged p (hp.imp And.left And.left)).trans (f.stable.frame p hp)
  · intro p hp
    exact (unchanged p (.inl hp)).trans (f.unchanged p hp)

end Quic.HpCore.ARM64
