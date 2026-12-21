import Proofs.QuicFramesOutRISCV64StoreRef
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}

def pointRefLog (b : Buffers) : List Event :=
  [⟨address b.entry 778,fetchWidth (address b.entry 778) 778,[]⟩,
   ⟨address b.entry 780,fetchWidth (address b.entry 780) 780,[]⟩]

theorem pointRefScope (e : Loaded l a) : Scoped .linuxRV a.b (pointRefLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 778)
    (by change 778 + _ ≤ 1012;have := (fw 778).2;omega) (fw 778).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 780)
    (by change 780 + _ ≤ 1012;have := (fw 780).2;omega) (fw 780).1 noAccess) ?_
  exact .empty

theorem pointRef (e : Loaded l a) (h : Active l a s 778 n)
    {c : Address} (bank : Installed .linuxRV a.b m (bytes a s) (refSlots a c)) :
    ∃ t, Path engine .linuxRV a.b (pointRefLog a.b) s t ∧ BeforeRecord l a m n c t := by
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 21) (dst := 10) (by decide +kernel)
    (inst778 s (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.packet rfl
  rw [show (0:Address)+a.b.packet = a.b.packet by simp] at r0 p1
  let u := regStep l.actualEntry 778 s 10 a.b.packet
  change At (a := a) l u 780 at p1
  have h1 : Active l a u 780 n := h.regNext p1 (by decide)
  have pkt : HasWord u 10 a.b.packet := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 2) (dst := 11) (by decide +kernel)
    (inst780 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1.sp 192 rfl
  rw [pointRefLog,e.located.entry]
  exact ⟨_,r0.path.append r1.path,h1.regNext p2 (by decide),bank,pkt.regKeep (by decide),
    word_set (validReg _ (by decide)) _⟩

def cryptoPointLog (b : Buffers) : List Event :=
  [⟨address b.entry 786,fetchWidth (address b.entry 786) 786,[]⟩]

theorem cryptoPointScope (e : Loaded l a) : Scoped .linuxRV a.b (cryptoPointLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 786)
    (by change 786 + _ ≤ 1012;have := (fw 786).2;omega) (fw 786).1 noAccess) ?_
  exact .empty

theorem cryptoPoint (e : Loaded l a) (h : Active l a s 786 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (cryptoPointLog a.b) s t ∧ BeforeMark l a m n .crypto t := by
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 21) (dst := 10) (by decide +kernel)
    (inst786 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.packet 40 rfl
  rw [cryptoPointLog,e.located.entry]
  exact ⟨_,r0.path,h.regNext p1 (by decide),bank,word_set (validReg _ (by decide)) _⟩

def pingPointLog (b : Buffers) : List Event :=
  [⟨address b.entry 934,fetchWidth (address b.entry 934) 934,[]⟩]

theorem pingPointScope (e : Loaded l a) : Scoped .linuxRV a.b (pingPointLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 934)
    (by change 934 + _ ≤ 1012;have := (fw 934).2;omega) (fw 934).1 noAccess) ?_
  exact .empty

theorem pingPoint (e : Loaded l a) (h : Active l a s 934 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (pingPointLog a.b) s t ∧ BeforeMark l a m n .ping t := by
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 21) (dst := 10) (by decide +kernel)
    (inst934 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.packet 40 rfl
  rw [pingPointLog,e.located.entry]
  exact ⟨_,r0.path,h.regNext p1 (by decide),bank,word_set (validReg _ (by decide)) _⟩

end Quic.FramesOut.RISCV64
