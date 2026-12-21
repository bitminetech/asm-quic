import Proofs.QuicOnAckRISCV64GrowthWrites

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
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

variable {slots : List (Nat × Address)} {row : Receipt} {n : Address}

variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence} {t : RAMMachine}

variable {origin : RAMMachine}

theorem AtGrowth.memory (h : AtGrowth (origin := origin) a u slots row s)
    (e : Loaded l a) (code : GrowthImage a) :
    CCAckedRFC.RISCV64.referenceMemory (h.context e code) =
      ((growthValuesAt (h.context e code)).apply (fun w v => patchWord w (a.physical (growthPtr a.b)) v) s).mem := by
  unfold CCAckedRFC.RISCV64.referenceMemory CCAcked.RISCV64.referenceMemory GrowthInput.apply
  dsimp only [growthValuesAt]
  rw [show (0#64) = (0 : Address) by rfl]
  split
  · split <;> rfl
  rfl

theorem growthBack (e : Loaded l a) (code : GrowthImage a) (act : Active (origin := origin) l a q s 632)
    (h : AtGrowth (origin := origin) a u (scanSlots a q k m z n) row (callStep l.actualEntry (callOffset .grow) (a.b.child Call.grow.kind) s))
    (index : HasWord s 22 n) (batch : HasWord s 23 z.flags) (selected : HasWord s 24 (k.ptr a.b))
    (abi : CCAckedRFC.RISCV64.NormalReturn (h.context e code) t)
    (memory : t.mem = CCAckedRFC.RISCV64.referenceMemory (h.context e code)) :
    Indexed (origin := t) l a q k m (growthEffect a.b u row (snapshot a.b m)) z n t 636 := by
  let c := callStep l.actualEntry (callOffset .grow) (a.b.child Call.grow.kind) s
  have store := h.writes e code (flagSlot a q k m z n)
  rw [h.memory e code] at memory
  obtain ⟨pc,_,regs⟩ := abi
  have resident : ResidentFrame a.footprint c t := by
    refine ⟨?_,?_,?_⟩
    · intro q away
      symm
      apply regs <;> intro eq <;> subst q <;> apply away <;> simp [ScratchRegister]
    · intro i hi
      rw [memory];exact store.1.ram i hi
    · intro i hi
      rw [memory];exact store.1.retains i hi
  have frame : CallFrame a t t := by
    refine ⟨fun r hr => (h.frame.regs r hr).trans (resident.1 r fun h => hr (.inl (.inl h))),
      fun i hi => (h.frame.ram i hi).trans (resident.2 i hi),
      fun i hi => resident.retains i (h.frame.retains i hi),?_⟩
    exact fun _ _ hr => hr
  have bank : Installed .linuxRV a.b (growthEffect a.b u row (snapshot a.b m)) (bytes a t) (scanSlots a q k m z n) := by
    rw [bytes_mem_congr memory];exact store.2
  have ret : t.regs.get? .PC = some (address l.actualEntry 636) := by
    rw [address,← e.located.entry];exact pc
  have keep {n : Nat} {value : Address} (word : HasWord s n value)
      (safe : ¬ ScratchRegister (xreg n)) (saved : xreg n ≠ .x1) : HasWord t n value := by
    have old : HasWord c n value := word.callKeep saved
    have same := resident.regs (xreg n) safe
    unfold HasWord at *
    split at old <;> split <;> first | assumption | contradiction | (rw [← same];exact old)
  refine ⟨⟨⟨⟨ret,frame⟩,?_,?_,?_,?_,?_,?_,?_⟩,bank,?_,?_⟩,?_⟩
  · exact keep act.sp (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep act.arena (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep act.ranges (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep act.space (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep act.count (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep act.delay (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep act.connection (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep batch (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep selected (by simp [xreg,ScratchRegister]) (by decide)
  · exact keep index (by simp [xreg,ScratchRegister]) (by decide)

end Quic.OnAck.RISCV64
