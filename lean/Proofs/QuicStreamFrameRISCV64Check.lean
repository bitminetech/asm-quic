import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Active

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


def checkLog (b : Buffers) : List Event :=
  [⟨address b.entry 70,fetchWidth (address b.entry 70) 70,[(.read,localPtr .linuxRV b 120,8)]⟩,
   ⟨address b.entry 72,fetchWidth (address b.entry 72) 72,[]⟩]

theorem checkScope (e : Loaded l a) : Scoped .linuxRV a.b (checkLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 70)
    (by change 70 + _ ≤ 424;have := (fw 70).2;omega) (fw 70).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 120,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 120) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 120) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by change 72 + _ ≤ 424;have := (fw 72).2;omega) (fw 72).1 noAccess) ?_
  exact .empty

theorem checkGate (e : Loaded l a) (h : AfterGate l a s) :
    ∃ t, Path engine .linuxRV a.b (checkLog a.b) s t ∧
      Active l a t (if admitted a.b.q then 76 else 374) := by
  have g := e.geometry
  have hit := g.localInside (off := 120) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 120).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 120) 8 :=
    ⟨by decide,g.localAlign (off := 120) (by decide) (by decide),
      .inr (.inr (.inr (.inr hit)))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 120) 8 = decision a.b :=
    (mappedWord valid rfl).trans h.result
  obtain ⟨read,pc⟩ := one_load8 e h.pc (src := 2) (dst := 10) (by decide +kernel)
    (inst70 s (e.controls _ h.pc.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 232 rfl (localPtr .linuxRV a.b 120) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 70 s 10 (decision a.b)
  change At (origin := s) (a := a) l u 72 at pc
  have f : Active l a u 72 := h.start.regNext pc (by decide)
  have value : HasWord u 10 (decision a.b) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 374) (by decide +kernel)
    (inst72 u (e.controls _ pc.frame).2.2) .eq 302 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 70,fetchWidth (address l.actualEntry 70) 70,
    [(.read,reg s .x2+232,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision a.b) 0 = !admitted a.b.q := by
    rw [decision_eq];cases admitted a.b.q <;> decide
  simp only [test] at branch
  rw [checkLog,e.located.entry]
  cases allow : admitted a.b.q
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,f.skipNext branch.2⟩

end Quic.StreamFrame.RISCV64
