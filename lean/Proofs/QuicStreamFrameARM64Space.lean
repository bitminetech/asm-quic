import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Measure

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

def roomLog (b : Buffers) : List Event :=
  [⟨b.entry+196,4,[(.read,b.request+48,16)]⟩,
   ⟨b.entry+200,4,[]⟩,
   ⟨b.entry+204,4,[]⟩]

theorem roomScope (e : Loaded l a) : Scoped os.profile a.b (roomLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 196)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+48,16)) (show reads os.profile a.b (a.b.request+48) 16 from
        .inr (.inr (.inl (inside_offset g.args (d := 48) (by change 48+16 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Space {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) : Prop where
  active : Active a t (if a.b.q.room < overhead a.b.q fit then 480 else 208)
  header : reg t 24 = (headerWord a.b.q fit)
  room : reg t 9 = (roomWord a.b.q)
  start : reg t 10 = (startWord a.b.q)
  available : overhead a.b.q fit ≤ a.b.q.room →
    reg t 11 = (spareWord a.b.q fit)

theorem checkRoom (e : Loaded l a) {fit : representable a.b.q} (h : Active a s 196)
    (headSize : reg s 24 = (headerWord a.b.q fit)) :
    ∃ t, Path engine os.profile a.b (roomLog a.b) s t ∧
      Space a fit t ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have vals := h.bank.requestWords g e.fields (fun _ valid => Quic.TPWrite.ARM64.read_word _ _ valid)
  have hit : inside a.b.args (a.b.request+48) 8 := g.requestRead (d := 48) (by decide)
  have last : inside a.b.args (a.b.request+56) 8 := g.requestRead (d := 56) (by decide)
  have room : s.mem.read64 (reg s 22+48) = roomWord a.b.q := by
    rw [h.request,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.args hit)]
    exact vals.room
  let u := inst196 s
  let v := inst200 u
  have r0 := at_inst196 e h.frame h.live h.pc (h.frame.read e _ _ (by
    rw [h.request];exact .inr (.inr (.inl hit)))) (h.frame.read e _ _ (by
    rw [h.request,BitVec.add_assoc];exact .inr (.inr (.inl last))))
  have p1 : u.pc = a.b.entry+200 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst200 (s := u) e h.frame h.live p1
  have p2 : v.pc = a.b.entry+204 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst204 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (roomLog a.b) s (inst204 v) := by
    change Path engine os.profile a.b [⟨a.b.entry+196,4,[(.read,reg s 22+48,16)]⟩] s u at r0
    rw [h.request] at r0
    exact r0.append (r1.append r2)
  have available (ok : overhead a.b.q fit ≤ a.b.q.room) : reg v 11 = spareWord a.b.q fit := by
    change s.mem.read64 (reg s 22+48) - reg s 24 = _
    rw [room,headSize,subtraction ok]
  have start : reg v 10 = startWord a.b.q := by
    change s.mem.read64 (reg s 22+48+8) = _
    rw [h.request,BitVec.add_assoc,show (48:Address)+8 = 56 from rfl,
      Quic.TPWrite.ARM64.read_word _ _ (subvalid g.args last)]
    exact vals.start
  have flag : Arm64.ConditionHolds .CC v.pstate = decide (a.b.q.room < overhead a.b.q fit) := by
    have lhs : reg u 9 = roomWord a.b.q := room
    have rhs : reg u 24 = headerWord a.b.q fit := headSize
    change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (reg u 9) (~~~reg u 24) true).2 = _
    rw [unsignedBelow,lhs,rhs,roomNat,headerNat]
  rw [inst204,flag] at path
  by_cases short : a.b.q.room < overhead a.b.q fit
  · have pc : v.pc+276 = a.b.entry+480 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [short,decide_true,if_true,pc] at path
    refine ⟨_,path,⟨?_,headSize,room,start,available⟩,rfl⟩
    rw [if_pos short]
    exact ⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.vectors,h.platform⟩
  · have pc : v.pc+4 = a.b.entry+208 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [short,decide_false,Bool.false_eq_true,if_false,pc] at path
    refine ⟨_,path,⟨?_,headSize,room,start,available⟩,rfl⟩
    rw [if_neg short]
    exact ⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.vectors,h.platform⟩

end Quic.StreamFrame.ARM64
