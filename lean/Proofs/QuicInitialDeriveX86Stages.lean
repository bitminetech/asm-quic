import Expected.QuicInitialDeriveX86Front
import Proofs.QuicInitialDeriveX86Resume

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



def intake (base : Val) (s : Cpu) : Intake :=
  ⟨beforeSalt base s,copyLog base s (base+3952) 1592 20,
    beforeCID base s,copyLog base s (s.regs.rsi+8) 1640 (count s),cidReloadLog base s ++ launchLog base s⟩

theorem intakePublic (g : Public s t) :
    intake base s = intake base t := by
  obtain ⟨sp,_,source,size,_⟩ := g
  unfold intake beforeSalt beforeCID initLog copyLog saltReloadLog cidReloadLog cidHeaderLog launchLog
    saltStoreLog cidStoreLog spot bottom
  rw [sp,source,size]

theorem stages (e : Entry os base s) (c : CopyCode base s) (r : ExtractCode os base s) :
    ∃ t, Stages base s (intake base s) t ∧ ForExtract os base s t := by
  obtain ⟨a,b,path,copy1,pos,hs⟩ := saltCall e c
  obtain ⟨v,w,q,copy2,atW,sk,mk⟩ := cidCall e c pos hs
  obtain ⟨z,back,atZ,mem⟩ := cidReload e atW
  rw [← mem] at sk mk
  obtain ⟨t,call,ready⟩ := launch e r.target atZ sk mk
  refine ⟨t,⟨a,b,v,w,path,copy1,q,copy2,back.trans call,?_⟩,ready⟩
  have size := e.length
  have pre : (beforeSalt base s).length = 26 := by rfl
  have mid : (beforeCID base s).length = 18 := by rfl
  have last : (cidReloadLog base s ++ launchLog base s).length = 9 := by rfl
  simp only [Intake.steps,intake,pre,mid,last,copyLength]
  omega

#print axioms stages
end Quic.InitialDerive.X86_64
