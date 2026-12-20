import Proofs.QuicStreamFrameSetup
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86LengthSites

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

variable {fit : representable a.b.q}

def sizeSlots (q : Request) (fit : representable q) :=
  (120,frameSize q fit)::lengthSlots q fit

structure BeforeLength {os : OS} (a : Invocation os) (fit : representable a.b.q) (t : Cpu) : Prop where
  active : Active a t (callOffset .dataSize)
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) (sizeSlots a.b.q fit)
  arg : t.regs.rdi = localPtr os.profile a.b 40
  out : t.regs.rsi = localPtr os.profile a.b 48

def stageSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+227,5,[(.write,localPtr p b 56,8)]⟩,
   ⟨b.entry+232,5,[(.write,localPtr p b 40,8)]⟩,
   ⟨b.entry+237,4,[]⟩,
   ⟨b.entry+241,5,[(.write,localPtr p b 120,8)]⟩,
   ⟨b.entry+246,4,[(.read,b.request+56,8)]⟩,
   ⟨b.entry+250,3,[]⟩,
   ⟨b.entry+253,5,[(.write,localPtr p b 112,8)]⟩,
   ⟨b.entry+258,4,[(.read,b.request+48,8)]⟩,
   ⟨b.entry+262,5,[(.write,localPtr p b 104,8)]⟩,
   ⟨b.entry+267,5,[]⟩,
   ⟨b.entry+272,5,[]⟩]

theorem stageSizeScope (e : Loaded l a) : Scoped os.profile a.b (stageSizeLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 227)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 56,8)) (show writes os.profile a.b (localPtr os.profile a.b 56) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 40,8)) (show writes os.profile a.b (localPtr os.profile a.b 40) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 237)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 241)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 120,8)) (show writes os.profile a.b (localPtr os.profile a.b 120) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 246)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+56,8)) (show reads os.profile a.b (a.b.request+56) 8 from
        .inr (.inr (.inl (g.requestRead (d := 56) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 250)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 253)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 112,8)) (show writes os.profile a.b (localPtr os.profile a.b 112) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 258)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+48,8)) (show reads os.profile a.b (a.b.request+48) 8 from
        .inr (.inr (.inl (g.requestRead (d := 48) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 262)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 104,8)) (show writes os.profile a.b (localPtr os.profile a.b 104) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 267)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem stageSize (e : Loaded l a) (offer : Offer a fit s 227
    (plan a.b.q fit).count (plan a.b.q fit).fin)
    (id : Encoded os.profile a.b fit .streamID (bytes s.mem))
    (offset : Encoded os.profile a.b fit .streamOffset (bytes s.mem)) :
    ∃ t, Path engine os.profile a.b (stageSizeLog os.profile a.b) s t ∧ BeforeLength a fit t := by
  have g := e.geometry
  have h := offer.active
  have b0 : Setup os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial) [] :=
    ⟨h.bank,savedOutside a.initial os,id,offset⟩
  have ptr (d : Nat) : s.regs.rsp+BitVec.ofNat 64 d = localPtr os.profile a.b d := by
    rw [h.sp];exact localCell d
  have count : s.regs.rdx = lengthValue a.b.q fit := offer.count
  have p0 : s.rip = a.b.entry+227 := h.pc
  have w56 : writes os.profile a.b (localPtr os.profile a.b 56) 8 := localWrite g (by decide) (by decide)
  let s1 := inst227 s
  have r0 := at_inst227 (s := s) e h.frame h.live p0
  have p1 : s1.rip = a.b.entry+232 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have v227 : s.regs.rsp+56 = localPtr os.profile a.b 56 := ptr 56
  have step0 : Path engine os.profile a.b [⟨a.b.entry+227,5,[(.write,localPtr os.profile a.b 56,8)]⟩] s s1 := by
    rw [← v227]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p0] using r0
  have data56 : s.regs.rsi = finWord (plan a.b.q fit).fin := by
    rw [offer.flag]
  obtain ⟨f56,m56⟩ := store_at (s := s) e h.frame (t := s1) (w := finWord (plan a.b.q fit).fin) w56
    (by rw [← v227,← data56];rfl)
  have b56 := b0.add (i := 56) g (by decide) (by simp) m56
  have w40 : writes os.profile a.b (localPtr os.profile a.b 40) 8 := localWrite g (by decide) (by decide)
  let s2 := inst232 s1
  have r1 := at_inst232 (s := s1) e f56 h.live p1
  have p2 : s2.rip = a.b.entry+237 := by
    change s1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have v232 : s1.regs.rsp+40 = localPtr os.profile a.b 40 := ptr 40
  have step1 : Path engine os.profile a.b [⟨a.b.entry+232,5,[(.write,localPtr os.profile a.b 40,8)]⟩] s1 s2 := by
    rw [← v232]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p1] using r1
  have data40 : s.regs.rdx = lengthValue a.b.q fit := by
    rw [count]
  obtain ⟨f40,m40⟩ := store_at (s := s1) e f56 (t := s2) (w := lengthValue a.b.q fit) w40
    (by rw [← v232,← data40];rfl)
  have b40 := b56.add (i := 40) g (by decide) (by simp <;> decide) m40
  let s3 := inst237 s2
  have r2 := at_inst237 (s := s2) e f40 h.live p2
  have p3 : s3.rip = a.b.entry+241 := by
    change s2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have step2 : Path engine os.profile a.b [⟨a.b.entry+237,4,[]⟩] s2 s3 := by
    simpa [observe,p2] using r2
  have w120 : writes os.profile a.b (localPtr os.profile a.b 120) 8 := localWrite g (by decide) (by decide)
  let s4 := inst241 s3
  have r3 := at_inst241 (s := s3) e f40 h.live p3
  have p4 : s4.rip = a.b.entry+246 := by
    change s3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have v241 : s3.regs.rsp+120 = localPtr os.profile a.b 120 := ptr 120
  have step3 : Path engine os.profile a.b [⟨a.b.entry+241,5,[(.write,localPtr os.profile a.b 120,8)]⟩] s3 s4 := by
    rw [← v241]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p3] using r3
  have data120 : s.regs.rax+s.regs.rdx = frameSize a.b.q fit := by
    rw [offer.header,count];rfl
  obtain ⟨f120,m120⟩ := store_at (s := s3) e f40 (t := s4) (w := frameSize a.b.q fit) w120
    (by rw [← v241,← data120];rfl)
  have b120 := b40.add (i := 120) g (by decide) (by simp <;> decide) m120
  let s5 := inst246 s4
  have r4 := at_inst246 (s := s4) e f120 h.live p4
  have p5 : s5.rip = a.b.entry+250 := by
    change s4.rip+4 = _
    rw [p4,BitVec.add_assoc];rfl
  have v246 : s4.regs.r13+56 = a.b.request+56 := congrArg (· + 56) h.request
  have step4 : Path engine os.profile a.b [⟨a.b.entry+246,4,[(.read,a.b.request+56,8)]⟩] s4 s5 := by
    rw [← v246]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p4] using r4
  have val56 : s4.mem.readSize .q (s4.regs.r13+56) = startWord a.b.q := by
    erw [v246,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.args (g.requestRead (d := 56) (by decide)))]
    exact (b120.bank.requestWords g e.fields (fun _ valid => Quic.TPWrite.X86_64.read_word _ _ valid)).start
  let s6 := inst250 s5
  have r5 := at_inst250 (s := s5) e f120 h.live p5
  have p6 : s6.rip = a.b.entry+253 := by
    change s5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  have step5 : Path engine os.profile a.b [⟨a.b.entry+250,3,[]⟩] s5 s6 := by
    simpa [observe,p5] using r5
  have w112 : writes os.profile a.b (localPtr os.profile a.b 112) 8 := localWrite g (by decide) (by decide)
  let s7 := inst253 s6
  have r6 := at_inst253 (s := s6) e f120 h.live p6
  have p7 : s7.rip = a.b.entry+258 := by
    change s6.rip+5 = _
    rw [p6,BitVec.add_assoc];rfl
  have v253 : s6.regs.rsp+112 = localPtr os.profile a.b 112 := ptr 112
  have step6 : Path engine os.profile a.b [⟨a.b.entry+253,5,[(.write,localPtr os.profile a.b 112,8)]⟩] s6 s7 := by
    rw [← v253]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p6] using r6
  have data112 : s.regs.rax+s4.mem.readSize .q (s4.regs.r13+56) = payloadStart a.b.q fit := by
    rw [offer.header,val56];rfl
  obtain ⟨f112,m112⟩ := store_at (s := s6) e f120 (t := s7) (w := payloadStart a.b.q fit) w112
    (by rw [← v253,← data112];rfl)
  have b112 := b120.add (i := 112) g (by decide) (by simp <;> decide) m112
  let s8 := inst258 s7
  have r7 := at_inst258 (s := s7) e f112 h.live p7
  have p8 : s8.rip = a.b.entry+262 := by
    change s7.rip+4 = _
    rw [p7,BitVec.add_assoc];rfl
  have v258 : s7.regs.r13+48 = a.b.request+48 := congrArg (· + 48) h.request
  have step7 : Path engine os.profile a.b [⟨a.b.entry+258,4,[(.read,a.b.request+48,8)]⟩] s7 s8 := by
    rw [← v258]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p7] using r7
  have val48 : s7.mem.readSize .q (s7.regs.r13+48) = roomWord a.b.q := by
    erw [v258,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.args (g.requestRead (d := 48) (by decide)))]
    exact (b112.bank.requestWords g e.fields (fun _ valid => Quic.TPWrite.X86_64.read_word _ _ valid)).room
  have w104 : writes os.profile a.b (localPtr os.profile a.b 104) 8 := localWrite g (by decide) (by decide)
  let s9 := inst262 s8
  have r8 := at_inst262 (s := s8) e f112 h.live p8
  have p9 : s9.rip = a.b.entry+267 := by
    change s8.rip+5 = _
    rw [p8,BitVec.add_assoc];rfl
  have v262 : s8.regs.rsp+104 = localPtr os.profile a.b 104 := ptr 104
  have step8 : Path engine os.profile a.b [⟨a.b.entry+262,5,[(.write,localPtr os.profile a.b 104,8)]⟩] s8 s9 := by
    rw [← v262]
    simpa [observe,Ea.addr,Ea.offset,Regs.get,p8] using r8
  have data104 : s4.mem.readSize .q (s4.regs.r13+56)+s7.mem.readSize .q (s7.regs.r13+48) = payloadEnd a.b.q := by
    rw [val56,val48,BitVec.add_comm];rfl
  obtain ⟨f104,m104⟩ := store_at (s := s8) e f112 (t := s9) (w := payloadEnd a.b.q) w104
    (by rw [← v262,← data104];rfl)
  have b104 := b112.add (i := 104) g (by decide) (by simp <;> decide) m104
  let s10 := inst267 s9
  have r9 := at_inst267 (s := s9) e f104 h.live p9
  have p10 : s10.rip = a.b.entry+272 := by
    change s9.rip+5 = _
    rw [p9,BitVec.add_assoc];rfl
  have step9 : Path engine os.profile a.b [⟨a.b.entry+267,5,[]⟩] s9 s10 := by
    simpa [observe,p9] using r9
  let s11 := inst272 s10
  have r10 := at_inst272 (s := s10) e f104 h.live p10
  have p11 : s11.rip = a.b.entry+277 := by
    change s10.rip+5 = _
    rw [p10,BitVec.add_assoc];rfl
  have step10 : Path engine os.profile a.b [⟨a.b.entry+272,5,[]⟩] s10 s11 := by
    simpa [observe,p10] using r10
  have path : Path engine os.profile a.b (stageSizeLog os.profile a.b) s s11 :=
    step0.append (step1.append (step2.append (step3.append (step4.append (step5.append (step6.append (step7.append (step8.append (step9.append (step10))))))))))
  refine ⟨s11,path,⟨f104,p11,b104.original,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.direction,h.ambient⟩,?_,ptr 40,ptr 48⟩
  apply b104.reorder
  simp only [sizeSlots,lengthSlots,List.mem_cons,List.not_mem_nil]
  intro x hx
  rcases hx with h|h|h|h|h|h <;> simp [h] at *

end Quic.StreamFrame.X86_64
