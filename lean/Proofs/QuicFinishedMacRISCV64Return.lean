import Proofs.QuicFinishedMacRISCV64Mac

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Quic.HkdfExtract (Stack plus)
open Quic.HkdfExtract.RISCV64 (Area Loaded)
open Direct (ChildEffect Inner DirectCall)
open Native (Match)
variable {c d : CPU}

open Crypto.HMACSHA256.RISCV64 (ProgramExecution)
open Crypto.ARM64.Imported (read8_of_cell)

theorem kept (before : RegistersAgree t c) (after : RegistersAgree u d)
    (stable : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → d.reg r = c.reg r) (f : Native.Resident t u) :
    Kept t u := by
  refine ⟨?_,f.tags,f.effects,f.cycles,f.choices,f.retains⟩
  intro a ha
  by_cases sys : IsSystemRegister a
  · exact f.system a sys
  have two : a = .x3 ∨ a = .x4 := by
    cases a <;> first | contradiction | exact Or.inl rfl | exact Or.inr rfl | exact False.elim (sys (by decide))
  rcases two with rfl|rfl
  · rw [Native.x3 after,Native.x3 before,stable 3 (.inl rfl)]
  · rw [Native.x4 after,Native.x4 before,stable 4 (.inr rfl)]

theorem survive (e : Entry p base s perm) (g : Launched p base s t)
    (before : Match (scope p base s t perm) t c) (after : Match (scope p base s t perm) u d)
    (eff : ChildEffect (macLow s) (dst s) c d (salt p s t) (ikm p s t)) : Slots p s u := by
  intro i hi
  refine Eq.trans ?_ (g.held.slots i hi)
  apply mapped_agrees
  intro j hj
  let a := slot s i + BitVec.ofNat 64 j
  have addr : a = atByte (macLow s) (912 + 8 * i + j) := by
    rw [← plus,stackSlot];rfl
  have lo := (macArea e).index (i:=1136) (by decide)
  have value : a.toNat = (macLow s).toNat + (912 + 8 * i + j) := by
    rw [addr,(macArea e).index (by omega)]
  have hit : within (macLow s) 1312 a := by unfold within;omega
  exact (after.mirror a).trans ((read8_of_cell _ (eff.frame a (by unfold within;omega)
    (by unfold within;omega) (dstApart e a hit))).trans (before.mirror a).symm)

theorem writtenBack (e : Entry p base s perm) (g : Launched p base s t)
    (after : Match (scope p base s t perm) u d)
    {xs : List (List Access)}
    (run : ProgramExecution (hmacPC base) (cpu p base t perm)
      xs d)
    (inner : Inner (hmacPC base) (cpu p base t perm) (salt p s t) (ikm p s t) xs)
    (eff : ChildEffect (macLow s) (dst s) (cpu p base t perm) d (salt p s t) (ikm p s t)) :
    Written p base s u ∧ Post (bottom s) 1920 (pointers base s) (count p s) (view p s).byteAt (view p u).byteAt := by
  have h := matched (perm:=perm) g
  have fixed := Direct.fixed (loaded e g) (ready e g) run inner
  have frame : Frame t u (writes p s) := ⟨kept h.regs after.regs fixed after.live.1,after.live.2⟩
  refine ⟨⟨⟨?_,frame_trans g.frame frame⟩,?_,?_,survive e g h after eff⟩,?_⟩
  · exact after.regs.pc.trans (congrArg some (eff.pc.trans (reg1Eq g h)))
  · exact (Native.x2 after.regs).trans (congrArg some (eff.sp.trans (macStack s)))
  · exact (Native.x10 after.regs).trans (congrArg some eff.status)
  · apply commit e.buffers g.effect
    · intro i
      exact (eff.result i).trans (congrArg (fun v => some (UInt8.ofBitVec v)) (after.mirror _).symm)

    · intro a far dest
      have avoid : ¬within (macLow s) 1312 a := fun hit => far (macPart e hit)
      have scratch := (macArea e).index (i:=1136) (by decide)
      exact (after.mirror a).trans ((read8_of_cell _ (eff.frame a (by unfold within at avoid ⊢;omega)
        (by unfold within at avoid ⊢;omega) dest)).trans (h.mirror a).symm)

#print axioms writtenBack

end Quic.FinishedMac.RISCV64
