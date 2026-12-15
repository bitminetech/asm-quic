import Proofs.QuicHistoryReserveTraces
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64First

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem profileStack (os : OS) : os.profile.stack = 0 := by cases os <;> rfl

theorem stackFrame (os : OS) (b : Buffers) : b.stack os.profile = frame b := by cases os <;> rfl

theorem narrow {r q : Region} {x n} (inR : inside r x n) (sub : Within r q) :
    inside q x n := ⟨Nat.le_trans sub.1 inR.1,Nat.le_trans inR.2 sub.2⟩

def allocInvocation (c : Call os) (s : State) : HeapAlloc.ARM64.Invocation := ⟨s,c.d.b.extent⟩

theorem allocEntry (pc : s.pc = c.d.b.allocator)
    (live : s.status = .Running) (permission : Permission c.d.b s.mem)
    (image : Holds s.mem.read8 (c.d.b.code os.profile) (text os.profile))
    (args : HeapAlloc.ARM64.buffers c.d.allocLoad.actualEntry (allocInvocation c s) = c.d.allocBuffers)
    (heap : Nonempty (HeapAlloc.Heap (HeapAlloc.Registered.stateBytes (bytes s.mem) c.d.allocBuffers)
      c.d.allocBuffers.extent)) :
    HeapAlloc.ARM64.LoadedEntry c.d.allocLoad (allocInvocation c s) := by
  have link := c.data.loaded
  have both := allocLink (d := c.d) link image
  have ab := argBounds os.profile
  have rq := slotWithin c.d (i := argumentOffset os.profile) (by omega)
  have pl := slotWithin c.d (i := argumentOffset os.profile+8) (by omega)
  rw [stackFrame] at rq pl
  have al := stackAlign c.d
  rw [profileStack] at al
  have st := congrArg HeapAlloc.Registered.Buffers.stack args
  change s.sp = (c.d.b.stack os.profile).base at st
  refine ⟨pc.trans link.allocatorPC.symm,live,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [link.allocatorPC];exact permission.allocator
  · rw [args];exact both.2
  · rw [args,show HeapAlloc.ARM64.image.length = Registered.allocSize os.profile by cases os <;> rfl,
      ← profileStack os]
    exact both.1
  · rw [args];exact heap
  · exact (congrArg (fun x : Address => x.toNat % 16) st).trans al
  · rw [args]
    exact fun v w h => h.elim (permission.ramRead v w) (fun h => permission.stackRead _ _ (narrow h rq))
  · rw [args]
    exact fun v w h => h.elim (permission.ramWrite v w) (fun h => permission.stackWrite _ _ (narrow h pl))

theorem freeEntry {a : HeapFree.ARM64.Invocation} (init : a.initial = s)
    (pc : s.pc = c.d.b.release)
    (live : s.status = .Running) (permission : Permission c.d.b s.mem)
    (image : Holds s.mem.read8 (c.d.b.code os.profile) (text os.profile))
    (args : HeapFree.ARM64.buffers c.d.freeLoad.actualEntry a = c.d.freeBuffers)
    (valid : HeapFree.Registered.validOffset (bytes a.initial.mem)
      (HeapFree.ARM64.buffers c.d.freeLoad.actualEntry a) a.heap) :
    HeapFree.ARM64.LoadedEntry c.d.freeLoad a := by
  subst s
  have link := c.data.loaded
  have both := freeLink (d := c.d) link image
  have ab := argBounds os.profile
  have rq := slotWithin c.d (i := argumentOffset os.profile+16) (by omega)
  rw [stackFrame] at rq
  have al := stackAlign c.d
  rw [profileStack] at al
  have st := congrArg HeapFree.Registered.Buffers.stack args
  change a.initial.sp = (c.d.b.stack os.profile).base at st
  refine ⟨pc.trans link.releasePC.symm,live,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [link.releasePC];exact permission.release
  · rw [args];exact both.2
  · rw [args,show HeapFree.ARM64.image.length = Registered.freeSize os.profile by cases os <;> rfl,
      ← profileStack os]
    exact both.1
  · exact valid
  · exact (congrArg (fun x : Address => x.toNat % 16) st).trans al
  · rw [args]
    exact fun v w h => h.elim (permission.ramRead v w) (fun h => permission.stackRead _ _ (narrow h rq))
  · rw [args]
    exact permission.ramWrite

end Quic.HistoryReserve.ARM64
