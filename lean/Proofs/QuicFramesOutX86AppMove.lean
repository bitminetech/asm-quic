import Proofs.QuicFramesOutX86AppSites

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

variable {n : Nat}

open Quic.StreamFree.Registered (wordAt)

def appMoveLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1112,5,[(.read,cell p b 64,8)]⟩]

theorem appMoveScope (e : Loaded l a) : Scoped os.profile a.b (appMoveLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1112)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 64,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 64) (by cases os <;> decide) (by decide)))))))) ?_
  exact .empty


theorem appMove (e : Loaded l a) (h : Active a s 1112 n) {d : Nat}
    (answer : (wordAt (bytes s.mem) (scratchAt os.profile a.b 32)).toNat = d) :
    ∃ t, Path engine os.profile a.b (appMoveLog os.profile a.b) s t ∧ t.mem = s.mem ∧
      Active a t 1117 (n+d) := by
  let v := BitVec.ofNat 64 d
  have val : wordAt (bytes s.mem) (scratchAt os.profile a.b 32) = v := by
    simp [v,← answer]
  have cursor : a.b.atByte n + v = a.b.atByte (n+d) := atByte_add a.b n d
  have g := e.geometry
  have addr : scratchAt os.profile a.b 32 = cell os.profile a.b 64 := by cases os <;> rfl
  have loc : s.regs.rsp+64 = cell os.profile a.b 64 := by
    rw [h.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+64) = v := by
    rw [loc,← addr,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.scratch g.appOut),val]
  let r := inst1112 s
  have r0 := at_inst1112 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+64,8)]⟩] s r at r0
  rw [h.pc,loc] at r0
  have pc : r.rip = a.b.entry+1117 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have advance : r.regs.r12 = a.b.atByte (n+d) := by
    change s.regs.r12+s.mem.readSize .q (s.regs.rsp+64) = _
    rw [h.cursor,value,cursor]
  exact ⟨r,r0,rfl,⟨h.frame,pc,h.sp,h.arena,h.sprec,h.space,h.connection,advance,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
