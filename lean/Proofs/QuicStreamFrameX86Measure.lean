import Proofs.QuicStreamFrameRoom
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86RoomSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

theorem unsignedCarry (x y : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  have cf : (Flags.sub .q x y f).cf = decide (x.toNat < y.toNat) := by
    simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]
  simp only [Cc.eval,cf]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h,show ¬ x.toNat < y.toNat by omega]
  · simp [h,show x.toNat < y.toNat by omega]

theorem below (x y : Address) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  have carry := unsignedCarry x y f
  change (!Cc.b.eval (Flags.sub .q x y f)) = _ at carry
  cases eq : Cc.b.eval (Flags.sub .q x y f) <;> rw [eq] at carry <;> simp_all <;> omega

def measureLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+173,5,[(.read,localPtr p b 8,8)]⟩,
   ⟨b.entry+178,5,[(.read,localPtr p b 24,8)]⟩,
   ⟨b.entry+183,4,[]⟩]

theorem measureScope (e : Loaded l a) : Scoped os.profile a.b (measureLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 173)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 8,8)) (show reads os.profile a.b (localPtr os.profile a.b 8) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 8) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 178)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 24,8)) (show reads os.profile a.b (localPtr os.profile a.b 24) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 24) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 183)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem measure (e : Loaded l a) {fit : representable a.b.q} (h : Active a s 173)
    (id : Encoded os.profile a.b fit .streamID (bytes s.mem))
    (offset : Encoded os.profile a.b fit .streamOffset (bytes s.mem)) :
    ∃ t, Path engine os.profile a.b (measureLog os.profile a.b) s t ∧
      Active a t 187 ∧ t.regs.rax = (headerWord a.b.q fit) ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have ptr8 : s.regs.rsp+8 = localPtr os.profile a.b 8 := by
    rw [h.sp];exact localCell 8
  have word8 : s.mem.readSize .q (s.regs.rsp+8) = widthWord a.b.q fit .streamID := by
    rw [ptr8]
    erw [Quic.TPWrite.X86_64.read_word _ _ (Field.streamID.widthValid g)]
    exact id.size
  have ptr24 : s.regs.rsp+24 = localPtr os.profile a.b 24 := by
    rw [h.sp];exact localCell 24
  have word24 : s.mem.readSize .q (s.regs.rsp+24) = widthWord a.b.q fit .streamOffset := by
    rw [ptr24]
    erw [Quic.TPWrite.X86_64.read_word _ _ (Field.streamOffset.widthValid g)]
    exact offset.size
  let u := inst173 s
  have r0 := at_inst173 (s := s) e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+178 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let v := inst178 u
  have r1 := at_inst178 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+183 := by
    change u.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  let t := inst183 v
  have r2 := at_inst183 (s := v) e h.frame h.live p2
  have p3 : t.rip = a.b.entry+187 := by
    change v.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (measureLog os.profile a.b) s t := by
    have p0 : s.rip = a.b.entry+173 := h.pc
    have ptr : u.regs.rsp+24 = localPtr os.profile a.b 24 := ptr24
    rw [measureLog,← ptr8,← ptr]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p0,p1,p2] using
      r0.append (r1.append r2)
  refine ⟨t,path,⟨h.frame,p3,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.direction,h.ambient⟩,?_,rfl⟩
  change s.mem.readSize .q (s.regs.rsp+8) + s.mem.readSize .q (s.regs.rsp+24) + 3 = _
  rw [word8,word24,headerSum]

end Quic.StreamFrame.X86_64
