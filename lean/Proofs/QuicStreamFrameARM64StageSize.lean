import Proofs.QuicStreamFrameSetup
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64LengthSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

def sizeSlots (q : Request) (fit : representable q) :=
  lengthSlots q fit

structure BeforeLength {os : OS} (a : Invocation os) (fit : representable a.b.q) (t : Arm64.State) : Prop where
  active : Active a t (callOffset .dataSize)
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) (sizeSlots a.b.q fit)
  arg : reg t 0 = localPtr os.profile a.b 40
  out : reg t 1 = localPtr os.profile a.b 48
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit

def stageSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+232,4,[(.write,localPtr p b 56,8)]⟩,
   ⟨b.entry+236,4,[(.write,localPtr p b 40,8)]⟩,
   ⟨b.entry+240,4,[]⟩,
   ⟨b.entry+244,4,[]⟩,
   ⟨b.entry+248,4,[]⟩,
   ⟨b.entry+252,4,[(.write,localPtr p b 104,16)]⟩,
   ⟨b.entry+256,4,[]⟩,
   ⟨b.entry+260,4,[]⟩]

theorem stageSizeScope (e : Loaded l a) : Scoped os.profile a.b (stageSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 56,8)) (show writes os.profile a.b (localPtr os.profile a.b 56) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 40,8)) (show writes os.profile a.b (localPtr os.profile a.b 40) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 104,16)) (show writes os.profile a.b (localPtr os.profile a.b 104) 16 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageSize (e : Loaded l a) (offer : Offer a fit s 232
    (plan a.b.q fit).count (plan a.b.q fit).fin)
    (id : Encoded os.profile a.b fit .streamID (bytes s.mem))
    (offset : Encoded os.profile a.b fit .streamOffset (bytes s.mem)) :
    ∃ t, Path engine os.profile a.b (stageSizeLog os.profile a.b) s t ∧ BeforeLength a fit t := by
  have g := e.geometry
  have h := offer.active
  have b0 : Setup os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial) [] :=
    ⟨h.bank,savedOutside a.initial os,id,offset⟩
  have ptr (d : Nat) : s.sp+BitVec.ofNat 64 d = localPtr os.profile a.b d := by
    rw [h.sp];exact localCell d
  have count : reg s 26 = lengthValue a.b.q fit := offer.count
  have p0 : s.pc = a.b.entry+232 := h.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [h.sp];exact g.fp_aligned
  have hi : s.sp+104+8 = localPtr os.profile a.b 112 := by
    rw [BitVec.add_assoc];exact ptr 112
  have w56 : writes os.profile a.b (localPtr os.profile a.b 56) 8 := localWrite g (by decide) (by decide)
  let s1 := inst232 s
  have r0 := at_inst232 (s := s) e h.frame h.live p0 al
    (h.frame.write e _ _ (by rw [← ptr 56] at w56;exact w56))
  have p1 : s1.pc = a.b.entry+236 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have v232 : s.sp+56 = localPtr os.profile a.b 56 := ptr 56
  change Path engine os.profile a.b [⟨a.b.entry+232,4,[(.write,s.sp+56,8)]⟩] s s1 at r0
  rw [v232] at r0
  have data56 : reg s 12 = finWord (plan a.b.q fit).fin := by
    rw [offer.flag]
  obtain ⟨f56,m56⟩ := store_at (s := s) e h.frame (t := s1) (w := finWord (plan a.b.q fit).fin) w56
    (by rw [← v232,← data56];rfl)
  have b56 := b0.add (i := 56) g (by decide) (by simp) m56
  have w40 : writes os.profile a.b (localPtr os.profile a.b 40) 8 := localWrite g (by decide) (by decide)
  let s2 := inst236 s1
  have r1 := at_inst236 (s := s1) e f56 h.live p1 al
    (f56.write e _ _ (by rw [← ptr 40] at w40;exact w40))
  have p2 : s2.pc = a.b.entry+240 := by
    change s1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have v236 : s1.sp+40 = localPtr os.profile a.b 40 := ptr 40
  change Path engine os.profile a.b [⟨a.b.entry+236,4,[(.write,s1.sp+40,8)]⟩] s1 s2 at r1
  rw [v236] at r1
  have data40 : reg s 26 = lengthValue a.b.q fit := by
    rw [count]
  obtain ⟨f40,m40⟩ := store_at (s := s1) e f56 (t := s2) (w := lengthValue a.b.q fit) w40
    (by rw [← v236,← data40];rfl)
  have b40 := b56.add (i := 40) g (by decide) (by simp <;> decide) m40
  let s3 := inst240 s2
  have r2 := at_inst240 (s := s2) e f40 h.live p2
  have p3 : s3.pc = a.b.entry+244 := by
    change s2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let s4 := inst244 s3
  have r3 := at_inst244 (s := s3) e f40 h.live p3
  have p4 : s4.pc = a.b.entry+248 := by
    change s3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  let s5 := inst248 s4
  have r4 := at_inst248 (s := s4) e f40 h.live p4
  have p5 : s5.pc = a.b.entry+252 := by
    change s4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have w104 : writes os.profile a.b (localPtr os.profile a.b 104) 8 := localWrite g (by decide) (by decide)
  have w112 : writes os.profile a.b (localPtr os.profile a.b 112) 8 := localWrite g (by decide) (by decide)
  let s6 := inst252 s5
  have r5 := at_inst252 (s := s5) e f40 h.live p5 al
    (f40.write e _ _ (by rw [← ptr 104] at w104;exact w104))
    (f40.write e _ _ (by rw [← hi] at w112;exact w112))
  have p6 : s6.pc = a.b.entry+256 := by
    change s5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  have v252 : s5.sp+104 = localPtr os.profile a.b 104 := ptr 104
  change Path engine os.profile a.b [⟨a.b.entry+252,4,[(.write,s5.sp+104,16)]⟩] s5 s6 at r5
  rw [v252] at r5
  let mid := {s5 with mem := s5.mem.write64 (s5.sp+104) (reg s5 9)}
  have data104 : reg s 9+reg s 10 = payloadEnd a.b.q := by
    rw [offer.room,offer.start];rfl
  obtain ⟨f104,m104⟩ := store_at (s := s5) e f40 (t := mid) (w := payloadEnd a.b.q) w104
    (by rw [← v252,← data104];rfl)
  have b104 := b40.add (i := 104) g (by decide) (by simp <;> decide) m104
  have data112 : reg s 24+reg s 10 = payloadStart a.b.q fit := by
    rw [offer.header,offer.start];rfl
  obtain ⟨f112,m112⟩ := store_at (s := mid) e f104 (t := s6) (w := payloadStart a.b.q fit) w112
    (by rw [← hi,← data112];rfl)
  have b112 := b104.add (i := 112) g (by decide) (by simp <;> decide) m112
  let s7 := inst256 s6
  have r6 := at_inst256 (s := s6) e f112 h.live p6
  have p7 : s7.pc = a.b.entry+260 := by
    change s6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let s8 := inst260 s7
  have r7 := at_inst260 (s := s7) e f112 h.live p7
  have p8 : s8.pc = a.b.entry+264 := by
    change s7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (stageSizeLog os.profile a.b) s s8 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7)))))))
  refine ⟨s8,path,⟨f112,p8,b112.original,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.vectors,h.platform⟩,b112,ptr 40,ptr 48,count,?_⟩
  change reg s 24+reg s 26 = _
  rw [offer.header,count];rfl

end Quic.StreamFrame.ARM64
