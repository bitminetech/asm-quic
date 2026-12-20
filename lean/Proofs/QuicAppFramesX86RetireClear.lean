import Proofs.QuicAppFramesClear
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86RetireClearSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {flags : UInt64} {m : Bytes} {n : Nat}


def retireClearLog (b : Buffers) : List Event :=
  [⟨b.entry+433,11,[(.write,b.connection+224,8)]⟩]

theorem clearRetire (e : Loaded l a) (h : Active a s 433 n) (pre : Prepared a m s .retire) :
    ∃ t, Path engine os.profile a.b (retireClearLog a.b) s t ∧
      Active a t 444 n ∧ Prepared a (retireClear a.b m) t .retire ∧
      Scoped os.profile a.b (retireClearLog a.b) := by
  have g := e.geometry
  have wr := retireWrite os.profile a.b
  have hit := g.connectionRead (i := 224) (by decide)
  have p0 : s.rip = a.b.entry+433 := h.pc
  let t := inst433 s
  have path := at_inst433 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,11,[(.write,s.regs.rbx+224,8)]⟩] s t at path
  rw [p0,h.connection] at path
  have pc : t.rip = a.b.entry+444 := by
    change s.rip+11 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨f,mem⟩ := store_at e h.frame (t := t) (w := 0xffffffffffffffff) wr (by rw [← h.connection];rfl)
  refine ⟨t,path,⟨f,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    Installed.writeState pre g hit mem,?_⟩
  exact Scoped.cons (g.observed (d := 433) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.write,a.b.connection+224,8)) wr)) .empty

end Quic.AppFrames.X86_64
