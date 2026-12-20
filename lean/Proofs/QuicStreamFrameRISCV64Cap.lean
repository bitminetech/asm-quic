import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64AfterPut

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

def capLog (b : Buffers) : List Event :=
  [⟨address b.entry 104,fetchWidth (address b.entry 104) 104,[]⟩,
   ⟨address b.entry 106,fetchWidth (address b.entry 106) 106,[(.write,Field.cap .linuxRV b,8)]⟩]

theorem capScope (e : Loaded l a) : Scoped .linuxRV a.b (capLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 104)
    (by change 104 + _ ≤ 424;have := (fw 104).2;omega) (fw 104).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 106)
    (by change 106 + _ ≤ 424;have := (fw 106).2;omega) (fw 106).1 (singleAccess
      (x := (.write,Field.cap .linuxRV a.b,8)) (show writes .linuxRV a.b (Field.cap .linuxRV a.b) 8
        from Field.capWrite g))) ?_
  exact .empty

theorem setCap (e : Loaded l a) (fit : representable a.b.q)
    (h : Active l a s 104) :
    ∃ t, Path engine .linuxRV a.b (capLog a.b) s t ∧
      Active l a t 108 ∧ Staged a fit .streamID t := by
  have g := e.geometry
  have slot := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨li,pc⟩ := one_addi e h.pc (src := 0) (dst := 5) (by decide +kernel)
    (inst104 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let u := regStep l.actualEntry 104 s 5 8
  change At (origin := s) (a := a) l u 106 at pc
  have f : Active l a u 106 := h.regNext pc (by decide)
  have eight : HasWord u 5 8 := word_set (validReg _ (by decide)) _
  obtain ⟨store,last⟩ := one_store8 e pc (base := 2) (src := 5) (by decide +kernel)
    (inst106 u (e.controls _ pc.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ 8 (cell .linuxRV a.b 112) f.sp eight 112 rfl rfl slot.1 slot.1.2.1
  let t := storeStep l.actualEntry 106 u (a.physical (cell .linuxRV a.b 112)) 8 ((8 : Address).setWidth (8*8))
  change At (a := a) l t 108 s at last
  have r1 := store.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 106,
    fetchWidth (address l.actualEntry 106) 106,[(.write,reg u .x2+112,8)]⟩] u t at r1
  rw [reg2 f.sp] at r1
  have mem := slot_store (off := 106) (w := 8) (s := u) e slot
  have bank := f.bank.setCapacity g (savedOutside a.initial) mem
  rw [capLog,e.located.entry]
  exact ⟨t,li.path.append r1,⟨last.reset,bank.tail,f.sp.storeKeep,f.arena.storeKeep,f.stream.storeKeep,
    f.request.storeKeep,f.packet.storeKeep,f.output.storeKeep,f.report.storeKeep⟩,bank,by simp⟩

end Quic.StreamFrame.RISCV64
