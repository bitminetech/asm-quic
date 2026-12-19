import Proofs.QuicTPReadRISCV64LoopAt

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


theorem HasWord.skip {k off : Nat} {base v : Address}  (h : HasWord s k v) :
    HasWord (skipStep base off s) k v :=
  skip_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem HasWord.jump {k off : Nat} {base v : Address} {dest : Address} (h : HasWord s k v) :
    HasWord (jumpStep base off s dest) k v :=
  jump_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem guardDecode (s : RAMMachine)
    (cfi : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 66).run s = .ok (.BTYPE (810, rr 20, rr 19, .BGEU)) s := by
  change (encdec_backwards 0x3349f563).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled, hartSupports, run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,cfi,↓run_bind, ↓run_pure, ↓run_map, decodedReg, ↓reduceIte]
  all_goals rfl

def guardLog (b : Buffers) : List Event :=
  [⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[]⟩]

theorem loopGuard {cur : Address} {wire : Wire} {q : Pending} (e : Loaded l a)
    (h : LoopAt l a s 66 cur wire q) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((guardLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if wire.length = 0 then 876 else 70) cur wire q := by
  have r := one_branch e h.pc (lhs := 19) (rhs := 20) (target := 876)
    (by decide +kernel) (guardDecode s (e.controls _ h.pc.frame).2.2) .ge 810 cur a.b.stop
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.cursor h.stop rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 66) 66 s] = guardLog a.b := by
    rw [guardLog,e.located.entry];rfl
  have scope : Scoped .linuxRV a.b (guardLog a.b) := by
    have fw : 0 < fetchWidth (address a.b.entry 66) 66 ∧ fetchWidth (address a.b.entry 66) 66 ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    exact .cons (e.geometry.observed (d := 66)
      (by change 66 + _ ≤ 1088;have := fw.2;omega) fw.1 noAccess) .empty
  have high := h.mem.unread.stop
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at r
  rw [log] at r
  by_cases done : wire.length = 0
  · simp only [done,if_true,show a.b.stop.toNat ≤ cur.toNat by omega,decide_true] at r ⊢
    exact ⟨_,.block r.1.path scope,r.2,h.sp.jump,h.conn.jump,h.cursor.jump,h.stop.jump,h.seen.jump,h.mem⟩
  · simp only [done,if_false,show ¬ a.b.stop.toNat ≤ cur.toNat by omega,decide_false,Bool.false_eq_true] at r ⊢
    exact ⟨_,.block r.1.path scope,r.2,h.sp.skip,h.conn.skip,h.cursor.skip,h.stop.skip,h.seen.skip,h.mem⟩

end Quic.TPRead.RISCV64
