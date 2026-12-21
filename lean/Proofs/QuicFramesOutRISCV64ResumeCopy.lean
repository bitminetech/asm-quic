import Proofs.QuicFramesOutRISCV64ChooseCopy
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


structure PayloadDone (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (q : Quic.FramesOut.State) : Prop where
  active : Active l a s 750 (sizeCursor a.b q)
  dst : HasWord s 10 (a.b.atByte (payloadEnd a.b q))
  state : ∃ m, Installed .linuxRV a.b m (bytes a s) (cryptoSlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (payloadState a q)

def resumeCopyLog (b : Buffers) : List Event :=
  [⟨address b.entry 700,fetchWidth (address b.entry 700) 700,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 702,fetchWidth (address b.entry 702) 702,[]⟩]

theorem resumeCopyScope (e : Loaded l a) : Scoped .linuxRV a.b (resumeCopyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 700)
    (by change 700 + _ ≤ 1012;have := (fw 700).2;omega) (fw 700).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 232,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 232) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 702)
    (by change 702 + _ ≤ 1012;have := (fw 702).2;omega) (fw 702).1 noAccess) ?_
  exact .empty

theorem resumeCopy (e : Loaded l a) (before : AfterCopy l a s q) :
    ∃ t, Path engine .linuxRV a.b (resumeCopyLog a.b) s t ∧ PayloadDone l a t q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have hit : (232,a.b.atByte (payloadEnd a.b q)) ∈ copySlots a q := .head _
  have p := h.atSite
  have ok : canRead a.b (cell .linuxRV a.b 232) 8 :=
    ⟨by decide,g.cellAlign (d := 232) (by decide) (by decide),bank.cellRead g hit⟩
  obtain ⟨mv,p1⟩ := one_load8 e p (src := 2) (dst := 10) (by decide +kernel)
    (inst700 s (e.controls _ p.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 232 rfl (cell .linuxRV a.b 232) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have word : mappedBytes (mapping a s) (cell .linuxRV a.b 232) 8 = a.b.atByte (payloadEnd a.b q) :=
    (mappedWord (bank.cellValid g hit) rfl).trans (bank.value _ _ hit)
  rw [word] at mv p1
  let u := regStep l.actualEntry 700 s 10 (a.b.atByte (payloadEnd a.b q))
  change At (a := a) l u 702 at p1
  have h1 : Active l a u 702 (sizeCursor a.b q) := h.regNext p1 (by decide)
  have dst : HasWord u 10 (a.b.atByte (payloadEnd a.b q)) := word_set (validReg _ (by decide)) _
  obtain ⟨jump,stop⟩ := one_jal e p1 (dest := 750) (by decide +kernel)
    (inst702 u (e.controls _ p1.frame).2.1) 48 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have path := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 700,fetchWidth (address l.actualEntry 700) 700,
    [(.read,reg s .x2+232,8)]⟩] s u at path
  rw [reg2 h.sp] at path
  rw [resumeCopyLog,e.located.entry]
  exact ⟨_,path.append jump.path,h1.jumpNext stop,dst.jump,m,bank.drop.drop,view⟩

end Quic.FramesOut.RISCV64
