import Expected.QuicInitialDeriveARM64Front
import Proofs.QuicInitialDeriveARM64Resume

namespace Quic.InitialDerive.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}



def intake (base : Address) (s : State) : Intake :=
  ⟨beforeSalt base s,copyLog base s (base+4472) 1528 20,
    beforeCID base s,copyLog base s (reg s 1+8) 1576 (count s),cidReloadLog base s ++ launchLog base s⟩

theorem intakePublic (g : Public s t) :
    intake base s = intake base t := by
  obtain ⟨sp,_,source,size,_⟩ := g
  unfold intake beforeSalt beforeCID initLog copyLog saltReloadLog cidReloadLog cidHeaderLog launchLog
    saltCountLog cidCountLog work spot bottom
  rw [sp,source,size]

theorem stages (e : Entry os base s) :
    ∃ t, Stages os base s (intake base s) t ∧ ForExtract os base s t := by
  obtain ⟨a,b,path,copy1,pos,hs⟩ := saltCall e
  obtain ⟨v,w,q,copy2,atW,sk,mk⟩ := cidCall e pos hs
  obtain ⟨z,back,atZ,mem⟩ := cidReload e atW
  rw [← mem] at sk mk
  obtain ⟨t,call,ready⟩ := launch e atZ sk mk
  refine ⟨t,⟨a,b,v,w,path,copy1,q,copy2,back.trans call,?_⟩,ready⟩
  have size := e.length
  have pre : (beforeSalt base s).length = 31 := by rfl
  have mid : (beforeCID base s).length = 21 := by rfl
  have last : (cidReloadLog base s ++ launchLog base s).length = 9 := by rfl
  have sz1 := copyLength base s (base+4472) 1528 20
  have sz2 := copyLength base s (reg s 1+8) 1576 (count s)
  simp only [Intake.steps,intake,pre,mid,last]
  omega

#print axioms stages
end Quic.InitialDerive.ARM64
