import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64CountSites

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

def countLog (b : Buffers) : List Event :=
  [⟨b.entry+208,4,[(.read,b.request+8,16)]⟩,
   ⟨b.entry+212,4,[]⟩,
   ⟨b.entry+216,4,[]⟩]

theorem countScope (e : Loaded l a) : Scoped os.profile a.b (countLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,16)) (show reads os.profile a.b (a.b.request+8) 16 from
        .inr (.inr (.inl (inside_offset g.args (d := 8) (by change 8+16 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 212)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Offer {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) (pc n : Nat) (fin : Bool) : Prop where
  active : Active a t pc
  header : reg t 24 = (headerWord a.b.q fit)
  room : reg t 9 = (roomWord a.b.q)
  start : reg t 10 = (startWord a.b.q)
  count : reg t 26 = (BitVec.ofNat 64 n)
  flag : reg t 12 = (finWord fin)

theorem compareCount (e : Loaded l a) {fit : representable a.b.q} (space : Space a fit s)
    (ok : overhead a.b.q fit ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (countLog a.b) s t ∧
      Offer a fit t (if a.b.q.count ≤ spare a.b.q fit then 232 else 220) a.b.q.count a.b.q.fin ∧
      reg t 11 = (spareWord a.b.q fit) ∧
      bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have h := space.active
  rw [if_neg (Nat.not_lt.mpr ok)] at h
  have available := space.available ok
  have vals := h.bank.requestWords g e.fields (fun _ valid => Quic.TPWrite.ARM64.read_word _ _ valid)
  have hit8 : inside a.b.args (a.b.request+8) 8 := g.requestRead (d := 8) (by decide)
  have hit16 : inside a.b.args (a.b.request+16) 8 := g.requestRead (d := 16) (by decide)
  have bound : (countWord a.b.q).toNat = a.b.q.count := by
    rw [countWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt vals.bounded]
  have amount : s.mem.read64 (reg s 22+16) = countWord a.b.q := by
    rw [h.request,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.args hit16)]
    exact vals.count
  have flag : s.mem.read64 (reg s 22+8) = finWord a.b.q.fin := by
    rw [h.request,Quic.TPWrite.ARM64.read_word _ _ (subvalid g.args hit8)]
    exact vals.fin
  have r0 := at_inst208 (s := s) e h.frame h.live h.pc (h.frame.read e _ _ (by
    rw [h.request];exact .inr (.inr (.inl hit8)))) (h.frame.read e _ _ (by
    rw [h.request,BitVec.add_assoc];exact .inr (.inr (.inl hit16))))
  let u := inst208 s
  have p1 : u.pc = a.b.entry+212 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst212 (s := u) e h.frame h.live p1
  let v := inst212 u
  have p2 : v.pc = a.b.entry+216 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst216 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (countLog a.b) s (inst216 v) := by
    change Path engine os.profile a.b [⟨a.b.entry+208,4,[(.read,reg s 22+8,16)]⟩] s u at r0
    rw [h.request] at r0
    exact r0.append (r1.append r2)
  have second : reg u 26 = countWord a.b.q := by
    change s.mem.read64 (reg s 22+8+8) = _
    rw [BitVec.add_assoc];exact amount
  have carry : Arm64.ConditionHolds .CS v.pstate = decide (a.b.q.count ≤ spare a.b.q fit) := by
    change Arm64.ConditionHolds .CS (Arm64.AddWithCarry64 (reg s 11) (~~~reg u 26) true).2 = _
    rw [unsignedCarry,available,second,bound,spareNat]
  rw [inst216,carry] at path
  by_cases enough : a.b.q.count ≤ spare a.b.q fit
  · have pc : v.pc+16 = a.b.entry+232 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [enough,decide_true,if_true,pc] at path ⊢
    exact ⟨_,path,⟨⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.vectors,h.platform⟩,space.header,space.room,space.start,second,flag⟩,available,rfl⟩
  · have pc : v.pc+4 = a.b.entry+220 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [enough,decide_false,Bool.false_eq_true,if_false,pc] at path ⊢
    exact ⟨_,path,⟨⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.vectors,h.platform⟩,space.header,space.room,space.start,second,flag⟩,available,rfl⟩

end Quic.StreamFrame.ARM64
