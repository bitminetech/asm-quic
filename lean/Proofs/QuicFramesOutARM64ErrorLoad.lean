import Proofs.QuicFramesOutNormal
import Proofs.QuicFramesOutARM64Staging
import Proofs.QuicFramesOutARM64Tag

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFrame.Registered (ByteWrite Placed)

def tagLog (b : Buffers) :=
  if b.flags &&& 1024 = 0 then transportTagLog b 0 else applicationTagLog b 0

theorem writeTag (e : Loaded l a) (h : Opened a s (choicePc a.b))
    (normal : regular a.b) (fit : a.b.start + 0 < 1184) :
    ∃ t m, Path engine os.profile a.b (tagLog a.b) s t ∧ Scoped os.profile a.b (tagLog a.b) ∧
      Active a t 340 1 ∧ Installed os.profile a.b m (bytes t.mem) (dataSlots a) ∧
      Placed (bytes a.initial.mem) m (a.b.atByte 0) [closeTag a.b] := by
  rw [choicePc] at h
  rw [tagLog,closeTag]
  by_cases eq : a.b.flags &&& 1024 = 0
  · rw [if_pos eq] at h
    rw [if_pos eq,if_pos eq]
    obtain ⟨t,path,go,wrote⟩ := transportTag e h.1 fit
    obtain ⟨m,wire,bank⟩ := h.2.placed e.geometry fit wrote.single
    exact ⟨t,m,path,transportTagScope e fit,go,bank,wire⟩
  · rw [if_neg eq,if_neg (show ¬ a.b.space ≠ 2 from fun ne => ne (normal.resolve_left eq))] at h
    rw [if_neg eq,if_neg eq]
    obtain ⟨t,path,go,wrote⟩ := applicationTag e h.1 fit
    obtain ⟨m,wire,bank⟩ := h.2.placed e.geometry fit wrote.single
    exact ⟨t,m,path,applicationTagScope e fit,go,bank,wire⟩

def errorLoadLog (b : Buffers) : List Event :=
  [⟨b.entry+340,4,[]⟩,
   ⟨b.entry+344,4,[(.read,b.connection+80,8)]⟩]

theorem errorLoadScope (e : Loaded l a) : Scoped os.profile a.b (errorLoadLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 340)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+80,8)) (.inl (g.connectionRead (i := 80) (by decide))))) ?_
  exact .empty

theorem errorLoad (e : Loaded l a) (h : Active a s 340 1)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (fit : a.b.start+0 < 1184) (wire : Placed (bytes a.initial.mem) m (a.b.atByte 0) [closeTag a.b]) :
    ∃ t, Path engine os.profile a.b (errorLoadLog a.b) s t ∧
      Active a t 348 1 ∧ Installed os.profile a.b m (bytes t.mem) (dataSlots a) ∧
      reg t 0 = a.b.atByte 1 ∧ reg t 1 = a.b.error.toBitVec := by
  have g := e.geometry
  have hit := g.connectionRead (i := 80) (by decide)
  have valid : (a.b.connection+80).toNat+8 ≤ 2^64 := subvalid g.state hit
  have err := bank.afterTag g e.fields (fun v fit => Quic.TPWrite.ARM64.read_word _ _ fit) fit wire
  let u := inst340 s
  let t := inst344 u
  have p1 : u.pc = a.b.entry+344 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have p2 : t.pc = a.b.entry+348 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r0 := at_inst340 e h.frame h.live h.pc
  have src : reg u 19 = a.b.connection := h.connection
  have r1 := at_inst344 (s := u) e h.frame h.live p1
    (h.frame.read e _ _ (by rw [src];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+344,4,[(.read,reg u 19+80,8)]⟩] u t at r1
  rw [src] at r1
  refine ⟨t,r0.append r1,⟨h.frame,p2,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
    h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,bank,h.cursor,?_⟩
  change s.mem.read64 (reg s 19+80) = _
  rw [h.connection,read_word _ _ valid];exact err

end Quic.FramesOut.ARM64
