import Proofs.QuicOnResetStreamX86LimitPublic
import Expected.QuicOnResetStreamX86LimitLease


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

theorem limitImage (e : Loaded load a) (lease : LimitLease a) (k : Limiting a m s) :
    Quic.RxLimits.X86_64.HasImage (limitLoad a).actualEntry s.mem := by
  rw [limitEntry e]
  refine lease s.mem ?_
  intro v live
  have h := e.geometry.codeProtected live
  exact k.frame v (fun yes => yes.elim h.1 (fun x => x.elim h.2.1 h.2.2))

theorem limitLinked (e : Loaded load a) :
    (limitLoad a).linkedEntry = RxLimits.linkedEntry (limitOS os).profile ∧
    (limitLoad a).linkedCall ∈ RxLimits.linkedCalls (limitOS os).profile := by
  have id := limitIdentity e.link
  cases os <;> exact id

theorem limitCanonical (e : Loaded load a) :
    ∀ i ∈ Quic.RxLimits.X86_64.offsets, canonical (RxLimits.address (limitLoad a).actualEntry i) = true := by
  rw [limitEntry e]
  intro i hi
  have bound : ∀ j ∈ Quic.RxLimits.X86_64.offsets, j < 148 := by decide +kernel
  have size : i < (a.b.limitsCode os.profile).size := by cases os <;> exact bound i hi
  have mem : a.b.limitsCode os.profile ∈ a.b.images os.profile := by simp [Buffers.images]
  have fit := e.geometry.executable mem
  have pos := Quic.HeapAlloc.Registered.offset_nat fit (d := i) (w := 1) size (by decide)
  apply (e.executable _ ⟨_,mem,?_⟩).2
  change (a.b.limitsCode os.profile).Contains
    ((a.b.limitsCode os.profile).base + BitVec.ofNat 64 i)
  unfold Region.Contains
  rw [pos]
  omega

theorem limitLoaded (e : Loaded load a) (lease : LimitLease a) (k : Limiting a m s)
    (nz : (resolved a.input).offset ≠ 0)
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (resolved a.input).arena) :
    Quic.RxLimits.X86_64.Loaded (limitOS os) (limitLoad a) s := by
  have g := e.geometry
  have pub := limitPublic e k nz same
  have geom := limitGeometry a.input g nz
  have back := limitResume e
  have aligned := g.child_aligned
  have outside := limitOutside g
  refine ⟨limitLinked e,by rw [pub,limitProfile]; exact geom,
    k.pc.trans (limitEntry e).symm,k.live,limitImage e lease k,
    ?_,k.link.trans back.symm,?_,limitCanonical e,?_⟩
  · rw [k.sp,aligned]; cases os <;> rfl
  · rw [back]
    exact (e.executable _ ⟨_,List.mem_cons_self,limitBack g⟩).2
  · rw [pub,back,limitProfile]
    exact outside

end Quic.OnResetStream.X86_64
