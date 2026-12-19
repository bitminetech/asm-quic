import Proofs.QuicTPReadRISCV64ReadSites

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def testLog (k : ReadKind) (b : Buffers) : List Event :=
  [⟨address b.entry (readOffset k),fetchWidth (address b.entry (readOffset k)) (readOffset k),[]⟩]

theorem testRange (k : ReadKind) (e : Loaded l a) (c : Children RAMMachine)
    (seg : Segment a.b (bytes a s) cur last wire)
    (pc : At (a := a) l s (readOffset k))
    (src : HasWord s 10 cur) (bound : HasWord s 11 last) :
    let t := if wire.length = 0 then jumpStep l.actualEntry (readOffset k) s (address l.actualEntry (readOffset k+72))
      else skipStep l.actualEntry (readOffset k) s
    Route engine .linuxRV a.b c ((testLog k a.b).map Observation.step) s t ∧
      At (a := a) l t (readOffset k + if wire.length = 0 then 72 else 4) := by
  have r := one_branch e pc (lhs := 10) (rhs := 11) (target := readOffset k+72)
    (readSite0 k) (readDecode0 k s (e.controls _ pc.frame).2.2) .ge 72 cur last
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) src bound rfl
    (by unfold address;rw [BitVec.add_assoc,BitVec.ofNat_add];rfl) (by cases k <;> decide)
  have log : [observe (address l.actualEntry (readOffset k)) (readOffset k) s] = testLog k a.b := by
    rw [testLog,e.located.entry];cases k <;> rfl
  have fw : 0 < fetchWidth (address a.b.entry (readOffset k)) (readOffset k) ∧
      fetchWidth (address a.b.entry (readOffset k)) (readOffset k) ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have top : readOffset k ≤ 316 := by cases k <;> decide
  have scope : Scoped .linuxRV a.b (testLog k a.b) := .cons (e.geometry.observed (d := readOffset k)
    (by change readOffset k + _ ≤ 1088;have := fw.2;omega) fw.1 noAccess) .empty
  have high := seg.size
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at r
  have w : instructionWidth (readOffset k) = 4 := readWidth0 k
  rw [log,w] at r
  by_cases done : wire.length = 0
  · simp only [done,if_true,show last.toNat ≤ cur.toNat by omega,decide_true] at r ⊢
    exact ⟨.block r.1.path scope,r.2⟩
  · simp only [done,if_false,show ¬ last.toNat ≤ cur.toNat by omega,decide_false,Bool.false_eq_true] at r ⊢
    exact ⟨.block r.1.path scope,r.2⟩

end Quic.TPRead.RISCV64
