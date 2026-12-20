import Proofs.QuicFramesOutNormal
import Proofs.QuicFramesOutX86Staging
import Proofs.QuicFramesOutX86Tag

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite Placed)

def tagLog (b : Buffers) :=
  if b.flags &&& 1024 = 0 then transportTagLog b 0 else applicationTagLog b 0

theorem writeTag (e : Loaded l a) (h : Opened a s (choicePc a.b))
    (normal : regular a.b) (fit : a.b.start + 0 < 1184) :
    ∃ t m, Path engine os.profile a.b (tagLog a.b) s t ∧ Scoped os.profile a.b (tagLog a.b) ∧
      Active a t 355 0 ∧ Installed os.profile a.b m (bytes t.mem) (dataSlots a) ∧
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
  [⟨b.entry+355,5,[]⟩,
   ⟨b.entry+360,4,[(.read,b.connection+80,8)]⟩]

theorem errorLoadScope (e : Loaded l a) : Scoped os.profile a.b (errorLoadLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 355)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+80,8)) (.inl (g.connectionRead (i := 80) (by decide))))) ?_
  exact .empty

theorem errorLoad (e : Loaded l a) (h : Active a s 355 0)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (fit : a.b.start+0 < 1184) (wire : Placed (bytes a.initial.mem) m (a.b.atByte 0) [closeTag a.b]) :
    ∃ t, Path engine os.profile a.b (errorLoadLog a.b) s t ∧
      Active a t 364 0 ∧ Installed os.profile a.b m (bytes t.mem) (dataSlots a) ∧
      t.regs.rdi = a.b.atByte 1 ∧ t.regs.rsi = a.b.error.toBitVec := by
  have g := e.geometry
  have hit := g.connectionRead (i := 80) (by decide)
  have valid : (a.b.connection+80).toNat+8 ≤ 2^64 := subvalid g.state hit
  have err := bank.afterTag g e.fields (fun v fit => Quic.TPWrite.X86_64.read_word _ _ fit) fit wire
  let u := inst355 s
  let t := inst360 u
  have p0 : s.rip = a.b.entry+355 := h.pc
  have p1 : u.rip = a.b.entry+360 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have p2 : t.rip = a.b.entry+364 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r0 := at_inst355 e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,5,[]⟩] s u at r0
  rw [p0] at r0
  have r1 := at_inst360 (s := u) e h.frame h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u.rip,4,[(.read,s.regs.rbx+80,8)]⟩] u t at r1
  rw [p1,h.connection] at r1
  refine ⟨t,r0.append r1,⟨h.frame,p2,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,
    h.live,h.direction,h.ambient⟩,bank,?_,?_⟩
  · change s.regs.r12 + 1 = _
    rw [h.cursor,atByte_next]
  · change s.mem.readSize .q (s.regs.rbx+80) = _
    rw [h.connection,read_word _ _ valid];exact err

end Quic.FramesOut.X86_64
