import Proofs.QuicInitialDeriveRISCV64Fixed
import Proofs.QuicInitialDeriveRISCV64Restore
import Proofs.QuicExpandLabelRISCV64Return
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (Routine EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (RoutineGrant ShaCode)
open Crypto.HKDFSHA256.RISCV64 (extract)
open Native (Match)
open Quic.HkdfExtract (atByte within plus)
variable {c d : CPU}

open Crypto.HMACSHA256.RISCV64 (ProgramExecution)
open Crypto.HKDFSHA256.RISCV64 (events)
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


structure Phase (p : Placement) (base : Address) (s t : RAMMachine) (off : Nat) (done : List UInt8) : Prop where
  pos : At p base s t off
  sp : HasWord t 2 (stack s)
  outPtr : HasWord t 18 (dst s)
  init : Native.Initialized t
  slots : Slots p s t
  progress : Progress (bottom s) 2048 (pointers base s) (view p s).byteAt (view p t).byteAt done
  seed : Quic.ExpandLabel.collect (view p t).byteAt (slot s 26) 32 =
    initial (input (pointers base s) (count p s) (view p s).byteAt)

theorem resume (e : Entry p base s perm) (g : ForExtract p base s t)
    (after : Match (scope p base s t perm) u d)
    {xs : List (List Access)}
    (run : ProgramExecution (hmacPC base) (cpu p base t perm)
      (events (hmacPC base) (cpu p base t perm) xs) d)
    (inner : Extract.Inner (hmacPC base) (cpu p base t perm)
      (input (pointers base s) (count p s) (view p s).byteAt) xs)
    (eff : Extract.ChildEffect (macLow s) (slot s 26) (cpu p base t perm) d
      (input (pointers base s) (count p s) (view p s).byteAt)) :
    Phase p base s u 240 [] := by
  have h := matched (perm:=perm) g
  have fixed := ABI.fixed (loaded e g) (ready e g) run inner
  have frame : Frame t u (writes p s) := ⟨kept h.regs after.regs fixed after.live.1,after.live.2⟩
  have low := localStack e
  have same (a : Addr) (lo : ¬within (macLow s) 912 a) (hi : ¬within (atByte (macLow s) 1184) 128 a)
      (out : ¬within (slot s 26) 32 a) : (view p u).byteAt a = (view p t).byteAt a :=
    (after.mirror a).trans ((read8_of_cell _ (eff.frame a lo hi out)).trans (h.mirror a).symm)
  refine ⟨⟨?_,frame_trans g.frame frame⟩,?_,?_,Quic.ExpandLabel.RISCV64.initializedAfter after.regs,
    ?_,beginFrame ?_,extracted ?_⟩
  · exact after.regs.pc.trans (congrArg some (eff.pc.trans (reg1Eq g h)))
  · exact (Native.x2 after.regs).trans (congrArg some (eff.sp.trans (macStack s)))
  · have dstEq : d.reg 18 = (cpu p base t perm).reg 18 := eff.preserved ⟨3,by decide⟩
    exact (Native.x18 after.regs).trans ((congrArg some dstEq).trans ((Native.x18 h.regs).symm.trans g.held.outPtr))
  · intro i hi
    refine Eq.trans ?_ (g.held.slots i hi)
    apply mapped_agrees
    intro j hj
    let a := slot s i + BitVec.ofNat 64 j
    have addr : a = atByte (macLow s) (912 + 8 * i + j) := by rw [← plus,stackSlot];rfl
    have value : a.toNat = (macLow s).toNat + (912 + 8 * i + j) := by
      rw [addr,low.index (by omega)]
    apply same a
    · unfold within;omega
    · rw [within,low.index (by decide)];omega
    · rw [← stackSlot,within,low.index (by decide)];omega
  · intro a off
    have small : ¬within (macLow s) 1328 a := by
      rw [← macAt]
      exact fun hit => off (inStack (total e) (by decide) _ hit)
    refine (same a ?_ ?_ ?_).trans (g.held.same a (fun hit => off (narrow e hit)))
    · unfold within at *;omega
    · exact fun hit => small (inStack low (by decide) a hit)
    · rw [← stackSlot]
      exact fun hit => small (inStack low (by decide) a hit)
  · intro i
    exact (eff.result i).trans (congrArg (fun v => some (UInt8.ofBitVec v)) (after.mirror _).symm)

#print axioms resume
end Quic.InitialDerive.RISCV64
