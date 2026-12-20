import Proofs.QuicStreamFrameGuards
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Offset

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

def emptyLog (b : Buffers) : List Event :=
  [⟨address b.entry 88,fetchWidth (address b.entry 88) 88,[(.read,b.request+8,8)]⟩,
   ⟨address b.entry 92,fetchWidth (address b.entry 92) 92,[(.read,b.request+16,8)]⟩,
   ⟨address b.entry 96,fetchWidth (address b.entry 96) 96,[]⟩,
   ⟨address b.entry 100,fetchWidth (address b.entry 100) 100,[]⟩]

theorem emptyScope (e : Loaded l a) : Scoped .linuxRV a.b (emptyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 88)
    (by change 88 + _ ≤ 424;have := (fw 88).2;omega) (fw 88).1 (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads .linuxRV a.b (a.b.request+8) 8 from
        .inr (.inr (.inl (g.requestRead (d := 8) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by change 92 + _ ≤ 424;have := (fw 92).2;omega) (fw 92).1 (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads .linuxRV a.b (a.b.request+16) 8 from
        .inr (.inr (.inl (g.requestRead (d := 16) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by change 96 + _ ≤ 424;have := (fw 96).2;omega) (fw 96).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 100)
    (by change 100 + _ ≤ 424;have := (fw 100).2;omega) (fw 100).1 noAccess) ?_
  exact .empty

theorem emptyGuard (e : Loaded l a) (h : Active l a s 88) :
    ∃ t, Path engine .linuxRV a.b (emptyLog a.b) s t ∧
      Active l a t (if empty a.b.q then 374 else 104) := by
  have g := e.geometry
  have hit8 : inside a.b.args (a.b.request+8) 8 := g.requestRead (d := 8) (by decide)
  have hit16 : inside a.b.args (a.b.request+16) 8 := g.requestRead (d := 16) (by decide)
  have same {v : Address} (hit : inside a.b.args v 8) := h.bank.requestWord g
    (prior := fun v => mappedBytes (mapping a a.initial) v 8)
    (after := fun v => mappedBytes (mapping a s) v 8)
    (fun _ valid => mappedWord valid rfl)
    (fun _ valid => mappedWord valid rfl) hit
  have access8 : canRead a.b (a.b.request+8) 8 :=
    ⟨by decide,g.requestAligned (d := 8) (by decide) (by decide),.inr (.inr (.inl hit8))⟩
  have access16 : canRead a.b (a.b.request+16) 8 :=
    ⟨by decide,g.requestAligned (d := 16) (by decide) (by decide),.inr (.inr (.inl hit16))⟩
  obtain ⟨read,pc⟩ := one_load8 e h.pc (src := 20) (dst := 5) (by decide +kernel)
    (inst88 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.request 8 rfl (a.b.request+8) rfl access8
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  let x := mappedBytes (mapping a s) (a.b.request+8) 8
  let u := regStep l.actualEntry 88 s 5 x
  change At (origin := s) (a := a) l u 92 at pc
  have f : Active l a u 92 := h.regNext pc (by decide)
  have firstWord : HasWord u 5 x := word_set (validReg _ (by decide)) _
  obtain ⟨count,p2⟩ := one_load8 e pc (src := 20) (dst := 6) (by decide +kernel)
    (inst92 u (e.controls _ pc.frame).2.2) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ f.request 16 rfl (a.b.request+16) rfl access16
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  let y := mappedBytes (mapping a u) (a.b.request+16) 8
  let v := regStep l.actualEntry 92 u 6 y
  change At (origin := s) (a := a) l v 96 at p2
  have f2 : Active l a v 96 := f.regNext p2 (by decide)
  have lhs : HasWord v 5 x := firstWord.regKeep (by decide)
  have rhs : HasWord v 6 y := word_set (validReg _ (by decide)) _
  let z := x ||| y
  obtain ⟨join,p3⟩ := one_reg e p2 (n := 5) (by decide +kernel)
    (inst96 v (e.controls _ p2.frame).2.2) (validReg _ (by decide)) z
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister])) (by
      have r1 := stage_reads l.actualEntry 96 5 _ (.inr (validReg _ (by decide))) lhs
      have r2 := stage_reads l.actualEntry 96 6 _ (.inr (validReg _ (by decide))) rhs
      change (execute_RTYPE (r (BitVec.ofNat 5 6)) (r (BitVec.ofNat 5 5))
        (r (BitVec.ofNat 5 5)) .OR).run (stage l.actualEntry 96 v) = _
      simp only [execute_RTYPE,run_bind,r1,r2,run_pure]
      erw [xregWrite _ 5 (validReg _ (by decide))]
      rfl)
  let w := regStep l.actualEntry 96 v 5 z
  change At (origin := s) (a := a) l w 100 at p3
  have ready : Active l a w 100 := f2.regNext p3 (by decide)
  have last : HasWord w 5 z := word_set (validReg _ (by decide)) _
  have branch := one_branch e p3 (lhs := 5) (rhs := 0) (target := 374) (by decide +kernel)
    (inst100 w (e.controls _ p3.frame).2.2) .eq 274 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    last rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  have second := count.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 88,fetchWidth (address l.actualEntry 88) 88,
    [(.read,reg s .x20+8,8)]⟩] s u at first
  change Path engine .linuxRV a.b [⟨address l.actualEntry 92,fetchWidth (address l.actualEntry 92) 92,
    [(.read,reg u .x20+16,8)]⟩] u v at second
  have req : reg s .x20 = a.b.request := by
    have ptr : s.regs.get? .x20 = some a.b.request := h.request
    simp [reg,ptr]
  have req' : reg u .x20 = a.b.request := by
    have ptr : u.regs.get? .x20 = some a.b.request := f.request
    simp [reg,ptr]
  rw [req] at first
  rw [req'] at second
  have cnt : y.toNat = a.b.q.count := (congrArg BitVec.toNat (same hit16)).trans e.fields.count
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds z 0 = decide (empty a.b.q) :=
    decide_eq_decide.mpr (bothZero _ x y ((same hit8).trans e.fields.fin) cnt)
  simp only [test] at branch
  rw [emptyLog,e.located.entry]
  by_cases skip : empty a.b.q
  · simp only [skip,decide_true,if_true] at branch ⊢
    exact ⟨_,first.append (second.append (join.path.append branch.1.path)),ready.jumpNext branch.2⟩
  · simp only [skip,decide_false,Bool.false_eq_true,if_false] at branch ⊢
    exact ⟨_,first.append (second.append (join.path.append branch.1.path)),ready.skipNext branch.2⟩

end Quic.StreamFrame.RISCV64
