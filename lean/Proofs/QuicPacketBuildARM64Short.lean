import Proofs.QuicPacketBuildLeading
import Proofs.QuicPacketBuildARM64ShortSetup

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

def shortBackLog (b : Buffers) : List Event :=
  [⟨b.entry+440,4,[]⟩]

theorem shortBackScope (e : Loaded l a) : Scoped os.profile a.b (shortBackLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure NumberReady (a : Invocation os) (t : Arm64.State)
    (xs : List UInt8) (gap : Nat) : Prop where
  active : Active a t 444 a.b.cursor
  sprec : reg t 26 = a.b.sprec
  bytesSet : Leading os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    (kept a) xs gap
  dst : reg t 24 = (a.b.atByte (xs.length+gap))

def shortLog (b : Buffers) :=
  shortSetupLog b ++ copyLog .short b (destMove b 1) ++ shortBackLog b

theorem shortScope (e : Loaded l a) : Scoped os.profile a.b (shortLog a.b) :=
  ((shortSetupScope e).append (copyScope (j := .short) e (e.geometry.destRoom (n := 1) (by decide)))).append
    (shortBackScope e)

theorem shortCost {b : Buffers} (g : Geometry os.profile b) : (shortLog b).length ≤ 152 := by
  rw [shortLog,List.length_append,List.length_append]
  have h := copyCost .short b (destMove b 1)
  change _ ≤ 7*b.destinationSize+1 at h
  have : (shortSetupLog b).length = 7 := rfl
  have : (shortBackLog b).length = 1 := rfl
  have := g.cid
  omega

theorem shortPath (e : Loaded l a) (c : HeaderStart a s 392) :
    ∃ t, Path engine os.profile a.b (shortLog a.b) s t ∧
      NumberReady a t (shortBytes a.b (bytes a.initial.mem)) 0 := by
  have g := e.geometry
  obtain ⟨u,setup,ready⟩ := shortSetup e c
  obtain ⟨v,copy,h,sprec,put,dst⟩ := copyRun e ready (g.destRoom (by decide)) rfl
  let xs := shortBytes a.b (bytes a.initial.mem)
  let dest := a.b.atByte (xs.length+0)
  have loc : reg v 0 = dest := by
    rw [shortEnd a.b (bytes a.initial.mem)] at dst
    exact dst
  have r := at_inst440 e h.frame h.live h.pc
  refine ⟨_,(setup.append copy).append r,
    ⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,
    sprec,put.short g,loc⟩
  change v.pc+4 = _
  rw [h.pc,BitVec.add_assoc];rfl

end Quic.PacketBuild.ARM64
