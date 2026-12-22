import Expected.QuicInitialDeriveRISCV64Front
import Proofs.QuicInitialDeriveRISCV64Resume

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



def intake (p : Placement) (base : Address) (s : RAMMachine) : Intake :=
  ⟨beforeSalt base s,copyLog base s (base+3872) 136 20,
    beforeCID base s,copyLog base s (cid s+8) 184 (count p s),cidReloadLog base s ++ launchLog base s⟩

theorem intakePublic (g : Public p s t) :
    intake p base s = intake p base t := by
  obtain ⟨sp,_,source,_,size⟩ := g
  unfold intake beforeSalt beforeCID initLog saveLog copyLog saltReloadLog cidReloadLog cidHeaderLog launchLog
    saltCountLog cidCountLog slot stack
  rw [sp,source,size]

theorem stages (e : Entry p base s perm) (g : CopyResources p base s) :
    ∃ t, Stages base s (intake p base s) t ∧ ForExtract p base s t := by
  obtain ⟨a,b,path,copy1,sz1,pos,hold,hs⟩ := saltCall e g
  obtain ⟨v,w,q,copy2,sz2,atW,hw,sk,mk⟩ := cidCall e g pos hold hs
  obtain ⟨z,back,atZ,hz,mem⟩ := cidReload e atW hw
  rw [← rdEq p mem,← sameView p mem] at sk mk
  obtain ⟨t,call,ready⟩ := launch e atZ hz sk mk
  refine ⟨t,⟨a,b,v,w,path,copy1,q,copy2,back.trans call,?_⟩,ready⟩
  have size := e.length
  have pre : (beforeSalt base s).length = 35 := by rfl
  have mid : (beforeCID base s).length = 18 := by rfl
  have last : (cidReloadLog base s ++ launchLog base s).length = 9 := by rfl
  simp only [Intake.steps,intake,pre,mid,last]
  omega

#print axioms stages
end Quic.InitialDerive.RISCV64
