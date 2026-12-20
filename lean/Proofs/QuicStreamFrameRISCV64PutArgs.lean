import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Cap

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
variable {ring : Load .linuxRV}

def idArgsLog (b : Buffers) : List Event :=
  [⟨address b.entry 108,fetchWidth (address b.entry 108) 108,[]⟩,
   ⟨address b.entry 112,fetchWidth (address b.entry 112) 112,[]⟩,
   ⟨address b.entry 114,fetchWidth (address b.entry 114) 114,[]⟩]

theorem idArgsScope (e : Loaded l a) : Scoped .linuxRV a.b (idArgsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 108)
    (by change 108 + _ ≤ 424;have := (fw 108).2;omega) (fw 108).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by change 112 + _ ≤ 424;have := (fw 112).2;omega) (fw 112).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 114)
    (by change 114 + _ ≤ 424;have := (fw 114).2;omega) (fw 114).1 noAccess) ?_
  exact .empty

theorem idArgs (e : Loaded l a) {fit : representable a.b.q} (h : Active l a s 108)
    (ready : Staged a fit .streamID s) :
    ∃ t, Path engine .linuxRV a.b (idArgsLog a.b) s t ∧
      BeforePut l a fit .streamID t := by
  obtain ⟨mv0,p1⟩ := one_addi e h.pc (src := 18) (dst := 10) (by decide +kernel)
    (inst108 s (e.controls _ h.pc.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.stream 32 rfl
  let u := regStep l.actualEntry 108 s 10 (Field.streamID.input a.b)
  change At (origin := s) (a := a) l u 112 at p1
  have a1 : Active l a u 112 := h.regNext p1 (by decide)
  have arg : HasWord u 10 (Field.streamID.input a.b) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 2) (dst := 11) (by decide +kernel)
    (inst112 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ a1.sp 112 rfl
  let v := regStep l.actualEntry 112 u 11 (Field.cap .linuxRV a.b)
  change At (origin := s) (a := a) l v 114 at p2
  have a2 : Active l a v 114 := a1.regNext p2 (by decide)
  have cap : HasWord v 11 (Field.cap .linuxRV a.b) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 12) (by decide +kernel)
    (inst114 v (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ a2.sp 120 rfl
  let t := regStep l.actualEntry 114 v 12 (Field.streamID.out .linuxRV a.b)
  change At (origin := s) (a := a) l t 116 at p3
  have a3 : Active l a t 116 := a2.regNext p3 (by decide)
  have out : HasWord t 12 (Field.streamID.out .linuxRV a.b) := word_set (validReg _ (by decide)) _
  rw [idArgsLog,e.located.entry]
  refine ⟨t,mv0.path.append (mv1.path.append mv2.path),a3,⟨ready.bank,ready.prior⟩,?_,?_,out⟩
  · apply HasWord.regKeep _ (by decide)
    exact arg.regKeep (by decide)
  · exact cap.regKeep (by decide)

def offsetArgsLog (b : Buffers) : List Event :=
  [⟨address b.entry 124,fetchWidth (address b.entry 124) 124,[]⟩,
   ⟨address b.entry 126,fetchWidth (address b.entry 126) 126,[]⟩,
   ⟨address b.entry 128,fetchWidth (address b.entry 128) 128,[]⟩]

theorem offsetArgsScope (e : Loaded l a) : Scoped .linuxRV a.b (offsetArgsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 124)
    (by change 124 + _ ≤ 424;have := (fw 124).2;omega) (fw 124).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 126)
    (by change 126 + _ ≤ 424;have := (fw 126).2;omega) (fw 126).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by change 128 + _ ≤ 424;have := (fw 128).2;omega) (fw 128).1 noAccess) ?_
  exact .empty

theorem offsetArgs (e : Loaded l a) {fit : representable a.b.q} (h : Active l a s 124)
    (ready : Staged a fit .streamOffset s) :
    ∃ t, Path engine .linuxRV a.b (offsetArgsLog a.b) s t ∧
      BeforePut l a fit .streamOffset t := by
  obtain ⟨mv0,p1⟩ := one_add e h.pc (lhs := 0) (rhs := 20) (dst := 10) (by decide +kernel)
    (inst124 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.request rfl
  rw [show (0 : Address)+a.b.request = a.b.request by simp] at mv0 p1
  let u := regStep l.actualEntry 124 s 10 (Field.streamOffset.input a.b)
  change At (origin := s) (a := a) l u 126 at p1
  have a1 : Active l a u 126 := h.regNext p1 (by decide)
  have arg : HasWord u 10 (Field.streamOffset.input a.b) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 2) (dst := 11) (by decide +kernel)
    (inst126 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ a1.sp 112 rfl
  let v := regStep l.actualEntry 126 u 11 (Field.cap .linuxRV a.b)
  change At (origin := s) (a := a) l v 128 at p2
  have a2 : Active l a v 128 := a1.regNext p2 (by decide)
  have cap : HasWord v 11 (Field.cap .linuxRV a.b) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_addi e p2 (src := 2) (dst := 12) (by decide +kernel)
    (inst128 v (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ a2.sp 136 rfl
  let t := regStep l.actualEntry 128 v 12 (Field.streamOffset.out .linuxRV a.b)
  change At (origin := s) (a := a) l t 130 at p3
  have a3 : Active l a t 130 := a2.regNext p3 (by decide)
  have out : HasWord t 12 (Field.streamOffset.out .linuxRV a.b) := word_set (validReg _ (by decide)) _
  rw [offsetArgsLog,e.located.entry]
  refine ⟨t,mv0.path.append (mv1.path.append mv2.path),a3,⟨ready.bank,ready.prior⟩,?_,?_,out⟩
  · apply HasWord.regKeep _ (by decide)
    exact arg.regKeep (by decide)
  · exact cap.regKeep (by decide)

end Quic.StreamFrame.RISCV64
