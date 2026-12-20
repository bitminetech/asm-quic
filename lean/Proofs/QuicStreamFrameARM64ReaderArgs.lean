import Proofs.QuicStreamFrameReaderKey
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ReaderSites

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

def stagedReader (q : Request) (fit : representable q) :=
  (96,arenaWord q)::(88,lengthValue q fit)::(80,q.offset.toBitVec)::sizeSlots q fit

theorem usedSlots (q : Request) (fit : representable q) :
    ∀ x ∈ readerSlots q fit, x ∈ stagedReader q fit := by
  intro x hx
  simp only [readerSlots,List.mem_cons,List.not_mem_nil] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|no <;> simp_all [stagedReader,sizeSlots,lengthSlots]

structure BeforeReader {os : OS} (a : Invocation os) (fit : representable a.b.q) (t : Arm64.State) : Prop where
  active : Active a t (callOffset .reader)
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial) (stagedReader a.b.q fit)
  pair : LengthPair os.profile a.b fit (bytes t.mem)
  arg0 : reg t 0 = a.b.stream
  arg1 : reg t 1 = a.b.arena
  arg2 : reg t 2 = localPtr os.profile a.b 80
  arg3 : reg t 3 = localPtr os.profile a.b 96
  arg4 : reg t 4 = a.b.output
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit

theorem arenaFirst (g : Geometry os.profile a.b) : inside a.b.state a.b.arena 8 :=
  includes (by change 8 ≤ a.b.q.arena;have := g.conn;omega)

def readerArgsLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+268,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+272,4,[(.write,localPtr p b 80,16)]⟩,
   ⟨b.entry+276,4,[(.read,b.arena,8)]⟩,
   ⟨b.entry+280,4,[(.write,localPtr p b 96,8)]⟩,
   ⟨b.entry+284,4,[]⟩,
   ⟨b.entry+288,4,[]⟩,
   ⟨b.entry+292,4,[]⟩,
   ⟨b.entry+296,4,[]⟩,
   ⟨b.entry+300,4,[]⟩]

theorem readerArgsScope (e : Loaded l a) : Scoped os.profile a.b (readerArgsLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 268)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b a.b.request 8 from
        .inr (.inr (.inl g.firstArg))))) ?_
  refine Scoped.cons (g.observed (d := 272)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 80,16)) (show writes os.profile a.b (localPtr os.profile a.b 80) 16 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.arena,8)) (show reads os.profile a.b a.b.arena 8 from
        .inl (arenaFirst g)))) ?_
  refine Scoped.cons (g.observed (d := 280)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 96,8)) (show writes os.profile a.b (localPtr os.profile a.b 96) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 284)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 288)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 292)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem readerArgs (e : Loaded l a) (h : SizedFrame a fit s) :
    ∃ t, Path engine os.profile a.b (readerArgsLog os.profile a.b) s t ∧ BeforeReader a fit t := by
  have g := e.geometry
  have act := h.active
  have ptr (d : Nat) : s.sp+BitVec.ofNat 64 d = localPtr os.profile a.b d := by
    rw [act.sp];exact localCell d
  have p0 : s.pc = a.b.entry+268 := act.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have hi : s.sp+80+8 = localPtr os.profile a.b 88 := by
    rw [BitVec.add_assoc];exact ptr 88
  have v268 : reg s 22 = a.b.request := act.request
  let s1 := inst268 s
  have r0 := at_inst268 (s := s) e act.frame act.live p0
    (act.frame.read e _ _ (by rw [v268];exact .inr (.inr (.inl g.firstArg))))
  have p1 : s1.pc = a.b.entry+272 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+268,4,[(.read,reg s 22,8)]⟩] s s1 at r0
  rw [v268] at r0
  have data80 : s.mem.read64 (reg s 22) = a.b.q.offset.toBitVec := by
    erw [v268,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.args g.firstArg)]
    exact h.setup.bank.offset_eq g e.fields (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
  have v272 : s1.sp+80 = localPtr os.profile a.b 80 := ptr 80
  have w80 : writes os.profile a.b (localPtr os.profile a.b 80) 8 := localWrite g (by decide) (by decide)
  have w88 : writes os.profile a.b (localPtr os.profile a.b 88) 8 := localWrite g (by decide) (by decide)
  let s2 := inst272 s1
  have r1 := at_inst272 (s := s1) e act.frame act.live p1 al
    (act.frame.write e _ _ (by rw [v272];exact w80))
    (act.frame.write e _ _ (by rw [← hi] at w88;exact w88))
  have p2 : s2.pc = a.b.entry+276 := by
    change s1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+272,4,[(.write,s1.sp+80,16)]⟩] s1 s2 at r1
  rw [v272] at r1
  let mid := {s1 with mem := s1.mem.write64 (s1.sp+80) (reg s1 9)}
  obtain ⟨f80,m80⟩ := store_at (s := s1) e act.frame (t := mid) (w := a.b.q.offset.toBitVec) w80
    (by rw [← v272,← data80];rfl)
  have b80 := h.setup.add (i := 80) g (by decide)
    (by simp [sizeSlots,lengthSlots] <;> decide) m80
  have l80 := h.pair.store (i := 80) g (by decide) m80
  obtain ⟨f88,m88⟩ := store_at (s := mid) e f80 (t := s2) (w := lengthValue a.b.q fit) w88
    (by rw [← hi,← h.count];rfl)
  have b88 := b80.add (i := 88) g (by decide)
    (by simp [sizeSlots,lengthSlots] <;> decide) m88
  have l88 := l80.store (i := 88) g (by decide) m88
  have v276 : reg s2 27 = a.b.arena := act.arena
  let s3 := inst276 s2
  have r2 := at_inst276 (s := s2) e f88 act.live p2
    (f88.read e _ _ (by rw [v276];exact .inl (arenaFirst g)))
  have p3 : s3.pc = a.b.entry+280 := by
    change s2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+276,4,[(.read,reg s2 27,8)]⟩] s2 s3 at r2
  rw [v276] at r2
  have data96 : s2.mem.read64 (reg s2 27) = arenaWord a.b.q := by
    erw [v276,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.state (arenaFirst g))]
    exact b88.bank.arenaWord_eq g e.fields (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
  have v280 : s3.sp+96 = localPtr os.profile a.b 96 := ptr 96
  have w96 : writes os.profile a.b (localPtr os.profile a.b 96) 8 := localWrite g (by decide) (by decide)
  let s4 := inst280 s3
  have r3 := at_inst280 (s := s3) e f88 act.live p3 al
    (f88.write e _ _ (by rw [v280];exact w96))
  have p4 : s4.pc = a.b.entry+284 := by
    change s3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  change Path engine os.profile a.b [⟨a.b.entry+280,4,[(.write,s3.sp+96,8)]⟩] s3 s4 at r3
  rw [v280] at r3
  obtain ⟨f96,m96⟩ := store_at (s := s3) e f88 (t := s4) (w := arenaWord a.b.q) w96
    (by rw [← v280,← data96];rfl)
  have b96 := b88.add (i := 96) g (by decide)
    (by simp [sizeSlots,lengthSlots] <;> decide) m96
  have l96 := l88.store (i := 96) g (by decide) m96
  let s5 := inst284 s4
  have r4 := at_inst284 (s := s4) e f96 act.live p4
  have p5 : s5.pc = a.b.entry+288 := by
    change s4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl
  let s6 := inst288 s5
  have r5 := at_inst288 (s := s5) e f96 act.live p5
  have p6 : s6.pc = a.b.entry+292 := by
    change s5.pc+4 = _
    rw [p5,BitVec.add_assoc];rfl
  let s7 := inst292 s6
  have r6 := at_inst292 (s := s6) e f96 act.live p6
  have p7 : s7.pc = a.b.entry+296 := by
    change s6.pc+4 = _
    rw [p6,BitVec.add_assoc];rfl
  let s8 := inst296 s7
  have r7 := at_inst296 (s := s7) e f96 act.live p7
  have p8 : s8.pc = a.b.entry+300 := by
    change s7.pc+4 = _
    rw [p7,BitVec.add_assoc];rfl
  let s9 := inst300 s8
  have r8 := at_inst300 (s := s8) e f96 act.live p8
  have p9 : s9.pc = a.b.entry+304 := by
    change s8.pc+4 = _
    rw [p8,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (readerArgsLog os.profile a.b) s s9 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8))))))))
  exact ⟨s9,path,⟨f96,p9,b96.original,act.sp,act.arena,act.stream,act.request,act.packet,act.output,
    act.report,act.live,act.vectors,act.platform⟩,b96,l96,act.stream,act.arena,ptr 80,ptr 96,
    act.output,h.count,h.total⟩

end Quic.StreamFrame.ARM64
