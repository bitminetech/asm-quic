import Proofs.QuicSlotARM64Integration
import Proofs.QuicConnDeadlineARM64Series
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)


variable (c)

theorem localFit {i n : Nat} (hi : i+n ≤ 64) (pos : 0 < n := by decide) :
    inside c.d.frame (atByte c.d.base i) n := by
  have h : c.d.frame.size = 64 := by cases os <;> rfl
  exact (portion c.loans.frameIn.1 (i := i) (n := n) (by rwa [h]) pos).2

theorem permitted {i : Nat} (hi : i+8 ≤ 64) (j : Nat) (hj : j < 8) :
    c.d.frame.Contains (atByte (atByte c.d.base i) j) := by
  have h := internal c.loans.frameIn.1 (localFit c hi)
  exact h.sub (member h.1 hj)

def spill (m : Memory) (i : Nat) (v : Address) := m.write64 (atByte c.d.base i) v
def peek (m : Memory) (j : Nat) := m.read64 (atByte c.d.base j)

theorem peekSelf (m : Memory) (v : Address) (i : Nat)
    :
    peek c (spill c m i v) i = v :=
  Slot.ARM64.word_roundtrip m _ _

theorem peekOther (m : Memory) (v : Address) (i j : Nat)
    (hi : i+8 ≤ 64) (hj : j+8 ≤ 64) (sep : i+8 ≤ j ∨ j+8 ≤ i) :
    peek c (spill c m i v) j = peek c m j := by
  have ht : c.d.base.toNat + 64 < 2^64 := by
    have h := c.loans.stack
    cases os <;> exact h
  have sub := internal c.loans.frameIn.1 (localFit c hi)
  have f : MemoryFrame (Region.mk (atByte c.d.base i) 8).Contains m (spill c m i v) :=
    MemoryFrame.word _ _ _ (fun _ hb => member sub.1 hb)
  apply f.read64
  intro b hb
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  change ¬ ((atByte c.d.base i).toNat ≤ (atByte c.d.base (j+b)).toNat ∧
    (atByte c.d.base (j+b)).toNat < (atByte c.d.base i).toNat + 8)
  rw [disp (by omega),disp (by omega)]
  omega

theorem wakeOther (m : Memory) (v : Address) (i : Nat)
    (hi : i+8 ≤ 64) :
    (spill c m i v).read64 c.d.wake = m.read64 c.d.wake := by
  have f : MemoryFrame c.d.frame.Contains m (spill c m i v) :=
    MemoryFrame.word _ _ _ (permitted c hi)
  apply f.read64
  exact fun _ hb hit => c.loans.output c.d.stack (by simp [Data.inputs]) _
    (member c.loans.wake hb) (c.loans.frameIn.sub hit)

theorem spillFrame (m : Memory) (v : Address) (i : Nat) (hi : i+8 ≤ 64) :
    MemoryFrame c.d.writable m (spill c m i v) :=
  MemoryFrame.word _ _ _ (fun j hj => .inl (permitted c hi j hj))

end Quic.ConnDeadline.ARM64
