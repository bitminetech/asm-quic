import Proofs.QuicAppFramesRISCV64TestIndex
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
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

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {n : Nat} {index : Address}

def AtIndex (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (m : Bytes) (n : Nat) (index : Address) :=
  Active l a s 640 n ∧
  Installed .linuxRV a.b m (bytes a s) (dataSlots a) ∧
  HasWord s 22 index

def firstIndexLog (b : Buffers) : List Event :=
  [⟨address b.entry 632,fetchWidth (address b.entry 632) 632,[]⟩,
   ⟨address b.entry 636,fetchWidth (address b.entry 636) 636,[(.read,b.connection+2184,8)]⟩]

theorem firstIndexScope (e : Loaded l a) : Scoped .linuxRV a.b (firstIndexLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 632)
    (by change 632 + _ ≤ 774;have := (fw 632).2;omega) (fw 632).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 636)
    (by change 636 + _ ≤ 774;have := (fw 636).2;omega) (fw 636).1 (singleAccess
      (x := (.read,a.b.connection+2184,8)) (show reads .linuxRV a.b (a.b.connection+2184) 8 from .inl (g.connectionRead (i := 2184) (by decide))))) ?_
  exact .empty

theorem firstIndex (e : Loaded l a) (h : Active l a s (controlEnd .streams) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (first : wordAt m (a.b.connection+2184) = index) :
    ∃ t, Path engine .linuxRV a.b (firstIndexLog a.b) s t ∧ AtIndex l a t m n index := by
  have valid : (a.b.connection+2184).toNat+8 ≤ 2^64 :=
    subvalid e.geometry.state (e.geometry.connectionRead (i := 2184) (by decide))
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst632 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.connection 2047 rfl
  let z := regStep l.actualEntry 632 s 31 (a.b.connection+2047)
  change At (a := a) l z 636 at p1
  have hz : Active l a z 636 n := h.regNext p1 (by decide)
  have src : HasWord z 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have ok : canRead a.b (a.b.connection+2184) 8 :=
    ⟨by decide,e.geometry.connectionAligned (d := 2184) (by decide) (by decide),.inl (e.geometry.connectionRead (i := 2184) (by decide))⟩
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 31) (dst := 22) (by decide +kernel)
    (inst636 z (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src 137 rfl (a.b.connection+2184)
    (by rw [BitVec.add_assoc];rfl) ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have zdata : mappedBytes (mapping a z) (a.b.connection+2184) 8 = index := by
    rw [mappedWord valid rfl]
    exact (bank.connectionWord e.geometry (d := 2184) (by decide)).trans first
  rw [zdata] at r1 p2
  let v := regStep l.actualEntry 636 z 22 index
  change At (a := a) l v 640 at p2
  have hv : Active l a v 640 n := ⟨p2,hz.sp.regKeep (by decide),hz.arena.regKeep (by decide),
    hz.packet.regKeep (by decide),hz.connection.regKeep (by decide),hz.cursor.regKeep (by decide),
    hz.limit.regKeep (by decide),hz.report.regKeep (by decide),hz.space.regKeep (by decide),
    hz.start.regKeep (by decide)⟩
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 636,fetchWidth (address l.actualEntry 636) 636,
    [(.read,reg z .x31+137,8)]⟩] z v at path
  have addr : reg z .x31+137 = a.b.connection+2184 := by
    have value : z.regs.get? .x31 = some (a.b.connection+2047) := src
    simp [reg,value,BitVec.add_assoc]
  rw [addr] at path
  rw [firstIndexLog,e.located.entry]
  exact ⟨v,r0.path.append path,hv,bank,word_set (validReg _ (by decide)) _⟩

end Quic.AppFrames.RISCV64
