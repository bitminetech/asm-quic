import Proofs.QuicStreamOutX86FeedSites
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutX86GateImage
import Proofs.QuicStreamOutX86AfterPut

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

variable {j : Field} {m : Bytes} {n : Nat}


def feedPC (j : Field) := callOffset j.call + 5

def feedLog (p : Profile) (b : Buffers) (j : Field) : List Event :=
  [⟨b.entry+BitVec.ofNat 64 (feedPC j),2,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (feedPC j+2),2,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (feedPC j+6),3,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (feedPC j+9),5,[]⟩,
   ⟨b.entry+BitVec.ofNat 64 (feedPC j+14),5,[(.read,Field.out p b,8)]⟩]

theorem feedScope (e : Loaded l a) (j : Field) :
    Scoped os.profile a.b (feedLog os.profile a.b j) := by
  have g := e.geometry
  unfold feedLog
  refine Scoped.cons (g.observed (d := feedPC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := feedPC j+2)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := feedPC j+6)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := feedPC j+9)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := feedPC j+14)
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,Field.out os.profile a.b,8)) (show reads os.profile a.b (Field.out os.profile a.b) 8 from
        .inr (.inr (.inr (subinside (Field.outStack g) (includes (by change 8 ≤ 16;decide)))))))) ?_
  exact .empty

theorem beginField (e : Loaded l a) (res : PutResult a m n j s)
    (fit : n + (j.encoded a.b.q).length ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (feedLog os.profile a.b j) s t ∧
      Moving a (bytes s.mem) n j t 0 (j.encoded a.b.q).length := by
  have h : Active a s (feedPC j) n := res.active
  have g := e.geometry
  have room : inside (a.b.stack os.profile) (Field.out os.profile a.b) 8 :=
    subinside (Field.outStack g) (includes (by change 8 ≤ 16;decide))
  have valid := subvalid g.stack room
  have len : s.mem.readSize .q (Field.out os.profile a.b) =
      BitVec.ofNat 64 (j.encoded a.b.q).length :=
    (Quic.TPWrite.X86_64.read_word _ _ valid).trans res.current.size
  have entry : progressPC j (j.encoded a.b.q).length = loopPC j := by
    rfl
  have filled := Copying.beginCopy res.current fit
  have ptr : s.regs.rsp+16 = Field.out os.profile a.b := by rw [h.sp];cases os <;> rfl
  have src : s.regs.rsp+24 = fieldSource os.profile a.b j 0 := by
    rw [h.sp,fieldSource,Vput.wireAddress,Field.out,localPtr,
      show bodyStart os.profile = 0 by cases os <;> rfl,BitVec.add_assoc];rfl
  have p0 := h.pc
  let u1 := inst232 s
  have r0 : Path engine os.profile a.b [observe s ⟨.bin .test .d (.reg .rax) (.reg .rax),2⟩] s u1 := by
    cases j
    · exact at_inst232 e h.frame h.live p0
    · exact at_inst282 e h.frame h.live p0
    · exact at_inst332 e h.frame h.live p0
    · exact at_inst518 e h.frame h.live p0
    · exact at_inst568 e h.frame h.live p0
    · exact at_inst768 e h.frame h.live p0
    · exact at_inst821 e h.frame h.live p0
  have p1 : u1.rip = a.b.entry + BitVec.ofNat 64 (feedPC j+2) := by
    change s.rip+2 = _
    rw [p0,BitVec.add_assoc];cases j <;> rfl
  let u2 := {u1 with rip := a.b.entry + BitVec.ofNat 64 (feedPC j+6)}
  have r1 : Path engine os.profile a.b [observe u1 ⟨.jcc .e 2,2⟩] u1 (inst234 u1) := by
    cases j
    · exact at_inst234 e h.frame h.live p1
    · exact at_inst284 e h.frame h.live p1
    · exact at_inst334 e h.frame h.live p1
    · exact at_inst520 e h.frame h.live p1
    · exact at_inst570 e h.frame h.live p1
    · exact at_inst770 e h.frame h.live p1
    · exact at_inst823 e h.frame h.live p1
  have good : Cc.e.eval u1.flags = true := by
    change Cc.e.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [res.zero];rfl
  have target : u1.rip+2+2 = a.b.entry+BitVec.ofNat 64 (feedPC j+6) := by
    rw [p1];cases j <;> simp only [BitVec.add_assoc] <;> rfl
  have canon : canonical (a.b.entry+BitVec.ofNat 64 (feedPC j+6)) = true :=
    (e.executable _ (g.site (d := feedPC j+6) (by rw [size os];cases j <;> decide))).2
  rw [inst234,if_pos good,target,Cpu.setRipChecked,if_pos canon] at r1
  have p2 : u2.rip = a.b.entry + BitVec.ofNat 64 (feedPC j+6) := rfl
  let u3 := inst238 u2
  have r2 : Path engine os.profile a.b [observe u2 ⟨.mov .q (.reg .rdi) (.reg .r12),3⟩] u2 u3 := by
    cases j
    · exact at_inst238 e h.frame h.live p2
    · exact at_inst288 e h.frame h.live p2
    · exact at_inst338 e h.frame h.live p2
    · exact at_inst524 e h.frame h.live p2
    · exact at_inst574 e h.frame h.live p2
    · exact at_inst774 e h.frame h.live p2
    · exact at_inst827 e h.frame h.live p2
  have p3 : u3.rip = a.b.entry + BitVec.ofNat 64 (feedPC j+9) := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];cases j <;> rfl
  let u4 := inst241 u3
  have r3 : Path engine os.profile a.b [observe u3 ⟨.lea .q .rsi {base := some .rsp, disp := 24},5⟩] u3 u4 := by
    cases j
    · exact at_inst241 e h.frame h.live p3
    · exact at_inst291 e h.frame h.live p3
    · exact at_inst341 e h.frame h.live p3
    · exact at_inst527 e h.frame h.live p3
    · exact at_inst577 e h.frame h.live p3
    · exact at_inst777 e h.frame h.live p3
    · exact at_inst830 e h.frame h.live p3
  have p4 : u4.rip = a.b.entry + BitVec.ofNat 64 (feedPC j+14) := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];cases j <;> rfl
  let u5 := inst246 u4
  have r4 : Path engine os.profile a.b [observe u4 ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}),5⟩] u4 u5 := by
    cases j
    · exact at_inst246 e h.frame h.live p4
    · exact at_inst296 e h.frame h.live p4
    · exact at_inst346 e h.frame h.live p4
    · exact at_inst532 e h.frame h.live p4
    · exact at_inst582 e h.frame h.live p4
    · exact at_inst782 e h.frame h.live p4
    · exact at_inst835 e h.frame h.live p4
  have p5 : u5.rip = a.b.entry + BitVec.ofNat 64 (feedPC j+19) := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];cases j <;> rfl
  have path : Path engine os.profile a.b (feedLog os.profile a.b j) s u5 := by
    have atSP : u4.regs.rsp+16 = Field.out os.profile a.b := ptr
    rw [feedLog,← atSP]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p0,p1,p2,p3,p4] using
      r0.append (r1.append (r2.append (r3.append r4)))
  refine ⟨u5,path,?_,filled,h.cursor,Nat.zero_add _,src,?_⟩
  · rw [entry,show loopPC j = feedPC j + 19 by cases j <;> rfl]
    exact ⟨h.frame,p5,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩
  · rw [← ptr] at len;exact len

def advanceLog (b : Buffers) (j : Field) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (nextPC j),3,[]⟩]

theorem advanceField (e : Loaded l a) (h : Active a s (nextPC j) n)
    {endPos : Nat} (dest : s.regs.rdi = a.b.atByte endPos) :
    ∃ t, Path engine os.profile a.b (advanceLog a.b j) s t ∧
      Active a t (nextPC j + 3) endPos ∧ t.mem = s.mem ∧
      Scoped os.profile a.b (advanceLog a.b j) := by
  have path : Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.reg .rdi),3⟩] s (inst253 s) := by
    cases j
    · exact at_inst253 e h.frame h.live h.pc
    · exact at_inst303 e h.frame h.live h.pc
    · exact at_inst353 e h.frame h.live h.pc
    · exact at_inst539 e h.frame h.live h.pc
    · exact at_inst589 e h.frame h.live h.pc
    · exact at_inst789 e h.frame h.live h.pc
    · exact at_inst842 e h.frame h.live h.pc
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s (inst253 s) at path
  rw [h.pc] at path
  have pc : (inst253 s).rip = a.b.entry + BitVec.ofNat 64 (nextPC j+3) := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc,BitVec.ofNat_add];rfl
  refine ⟨_,path,⟨h.frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,dest,h.limit,h.live,h.direction,h.ambient⟩,rfl,?_⟩
  exact Scoped.cons (e.geometry.observed (d := nextPC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) .empty

end Quic.StreamOut.X86_64
