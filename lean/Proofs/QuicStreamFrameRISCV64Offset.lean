import Proofs.QuicStreamFrameGuards
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64GuardSites

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)

def offsetLog (b : Buffers) : List Event :=
  [⟨address b.entry 76,fetchWidth (address b.entry 76) 76,[(.read,b.request,8)]⟩,
   ⟨address b.entry 80,fetchWidth (address b.entry 80) 80,[]⟩,
   ⟨address b.entry 84,fetchWidth (address b.entry 84) 84,[]⟩]

theorem offsetScope (e : Loaded l a) : Scoped .linuxRV a.b (offsetLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 76)
    (by change 76 + _ ≤ 424;have := (fw 76).2;omega) (fw 76).1 (singleAccess
      (x := (.read,a.b.request,8)) (show reads .linuxRV a.b (a.b.request) 8 from
        .inr (.inr (.inl g.firstArg))))) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by change 80 + _ ≤ 424;have := (fw 80).2;omega) (fw 80).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by change 84 + _ ≤ 424;have := (fw 84).2;omega) (fw 84).1 noAccess) ?_
  exact .empty

theorem offsetGuard (e : Loaded l a) (h : Active l a s 76) :
    ∃ t, Path engine .linuxRV a.b (offsetLog a.b) s t ∧
      Active l a t (if representable a.b.q then 88 else 390) := by
  have g := e.geometry
  have same {v : Address} (hit : inside a.b.args v 8) := h.bank.requestWord g
    (prior := fun v => mappedBytes (mapping a a.initial) v 8)
    (after := fun v => mappedBytes (mapping a s) v 8)
    (fun _ valid => mappedWord valid rfl)
    (fun _ valid => mappedWord valid rfl) hit
  have align : a.b.request.toNat%8 = 0 := g.aligned _ (by simp)
  have access : canRead a.b a.b.request 8 :=
    ⟨by decide,align,.inr (.inr (.inl g.firstArg))⟩
  obtain ⟨read,pc⟩ := one_load8 e h.pc (src := 20) (dst := 5) (by decide +kernel)
    (inst76 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.request 0 rfl a.b.request (BitVec.add_zero _) access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  have off : mappedBytes (mapping a s) a.b.request 8 = a.b.q.offset.toBitVec :=
    (same g.firstArg).trans e.fields.offset
  rw [off] at read pc
  let u := regStep l.actualEntry 76 s 5 a.b.q.offset.toBitVec
  change At (origin := s) (a := a) l u 80 at pc
  have f : Active l a u 80 := h.regNext pc (by decide)
  have value : HasWord u 5 a.b.q.offset.toBitVec := word_set (validReg _ (by decide)) _
  let z := a.b.q.offset.toBitVec >>> 48
  obtain ⟨shift,p2⟩ := one_reg e pc (n := 5) (by decide +kernel)
    (inst80 u (e.controls _ pc.frame).2.2) (validReg _ (by decide)) z
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister])) (by
      have r1 := stage_reads l.actualEntry 80 5 _ (.inr (validReg _ (by decide))) value
      change (execute_SHIFTIOP 48 (r (BitVec.ofNat 5 5)) (r (BitVec.ofNat 5 5)) .SRLI).run (stage l.actualEntry 80 u) = _
      simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
      erw [xregWrite _ 5 (validReg _ (by decide))]
      rfl)
  let v := regStep l.actualEntry 80 u 5 z
  change At (origin := s) (a := a) l v 84 at p2
  have ready : Active l a v 84 := f.regNext p2 (by decide)
  have last : HasWord v 5 z := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 390) (by decide +kernel)
    (inst84 v (e.controls _ p2.frame).2.2) .ne 306 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    last rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 76,fetchWidth (address l.actualEntry 76) 76,
    [(.read,reg s .x20,8)]⟩] s u at first
  have req : reg s .x20 = a.b.request := by
    have w : s.regs.get? .x20 = some a.b.request := h.request
    simp [reg,w]
  rw [req] at first
  have test : Quic.HeapFree.RISCV64.Condition.ne.holds z 0 = decide (¬representable a.b.q) :=
    decide_eq_decide.mpr (not_congr (highZero _))
  simp only [test] at branch
  rw [offsetLog,e.located.entry]
  by_cases fit : representable a.b.q
  · simp only [fit,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,if_true] at branch ⊢
    exact ⟨_,first.append (shift.path.append branch.1.path),ready.skipNext branch.2⟩
  · simp only [fit,not_false_eq_true,decide_true,if_true,if_false] at branch ⊢
    exact ⟨_,first.append (shift.path.append branch.1.path),ready.jumpNext branch.2⟩

end Quic.StreamFrame.RISCV64
