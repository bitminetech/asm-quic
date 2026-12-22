import Proofs.QuicOnFinARM64Repair
namespace Quic.OnFin.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}


open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)

theorem workIndex (e : Entry os base s) (hi : i < 80) :
    (atByte (work s) i).toNat = (bottom s).toNat+1792+i := by
  change (offset (work s) i).toNat = _
  rw [workAddr,spot,e.stack.index (by omega)]
  omega

theorem wireIndex (e : Entry os base s) (hi : i < 32) :
    (atByte (work s+32) i).toNat = (bottom s).toNat+1824+i := by
  change (atByte (atByte (work s) 32) i).toNat = _
  rw [plus,workIndex e (by omega)]
  omega

theorem Clean.word (c : Clean s m) (e : Entry os base s) (a v : Address)
    (loc : a = atByte (work s) i) (hi : i+8 ≤ 80) : Clean s (m.write64 a v) := by
  subst a
  have k := workIndex e (by omega : i < 80)
  have fit : (atByte (work s) i).toNat+8 ≤ 2^64 := by have := e.stack.fits;omega
  refine ⟨⟨store64 c.stable.keep,?_⟩,?_⟩
  · intro a ha
    have z := (e.apart ha).2
    refine (write64_outside _ _ _ _ ?_).trans (c.stable.frame a ha)
    intro j hj eq
    have sub := inside fit hj
    change within (atByte (work s) i) 8 (atByte (work s) i + BitVec.ofNat 64 j) at sub
    rw [← eq,within] at sub
    rw [within] at z
    omega
  · intro a ha
    apply Eq.trans _ (c.frame a ha)
    apply writeFrame _ _ _ fit
    unfold within at *
    omega

def copyByte (s t : State) (i : Nat) :=
  t.mem.write8 (atByte (work s+32) i) (t.mem.read8 (atByte (reg s 0) i))

theorem copyAway (ne : a ≠ atByte (work s+32) i) :
    (copyByte s t i).read8 a = t.mem.read8 a := by
  simp only [copyByte,Memory.read8,Memory.write8,if_neg ne]

theorem copyClean (e : Entry os base s) (r : Ready base s t i) (hi : i < 32) :
    Clean s (copyByte s t i) := by
  refine ⟨⟨store8 r.clean.stable.keep,?_⟩,?_⟩
  · intro a ha
    have ne : a ≠ atByte (work s+32) i := by
      intro eq
      have z := (e.apart ha).2
      rw [within,eq,wireIndex e hi] at z
      omega
    simp only [copyByte,Memory.write8,if_neg ne]
    exact r.clean.stable.frame _ ha
  · intro a ha
    have ne : a ≠ atByte (work s+32) i := by
      intro eq
      rw [within,eq,wireIndex e hi] at ha
      omega
    exact (copyAway ne).trans (r.clean.frame _ ha)

theorem copyMac (e : Entry os base s) (r : Ready base s t i) (hi : i < 32) :
    collect (copyByte s t i).read8 (work s) 32 =
      (Quic.FinishedMac.reference (inputs (pointers base s) (count s) s.mem.read8)).mac := by
  refine (collect_eq ?_).trans r.mac
  intro j hj
  apply copyAway
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [workIndex e (by omega),wireIndex e hi] at h
  omega

theorem copied (e : Entry os base s) (r : Ready base s t i) (hi : i < 32)
    (ok : Quic.OnFin.length (pointers base s) = 32) (hj : j < i+1) :
    (copyByte s t i).read8 (atByte (work s+32) j) = s.mem.read8 (atByte (reg s 0) j) := by
  by_cases eq : j = i
  · subst j
    refine Eq.trans ?_ (r.clean.frame _ (e.buffers.wire.away (show i < Quic.OnFin.length (pointers base s) by omega)))
    simp only [copyByte,Memory.read8,Memory.write8,if_true]
  · refine (copyAway ?_).trans (r.copied j (by omega))
    intro he
    have h := congrArg BitVec.toNat he
    rw [wireIndex e (by omega : j < 32),wireIndex e hi] at h
    omega

end Quic.OnFin.ARM64
