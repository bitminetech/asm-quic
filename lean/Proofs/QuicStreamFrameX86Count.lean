import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86CountSites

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

def countLog (b : Buffers) : List Event :=
  [⟨b.entry+200,4,[(.read,b.request+16,8)]⟩,
   ⟨b.entry+204,4,[(.read,b.request+8,8)]⟩,
   ⟨b.entry+208,3,[]⟩,
   ⟨b.entry+211,2,[]⟩]

theorem countScope (e : Loaded l a) : Scoped os.profile a.b (countLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 200)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+16,8)) (show reads os.profile a.b (a.b.request+16) 8 from
        .inr (.inr (.inl (inside_offset g.args (d := 16) (by change 16+8 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 204)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+8,8)) (show reads os.profile a.b (a.b.request+8) 8 from
        .inr (.inr (.inl (inside_offset g.args (d := 8) (by change 8+8 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 211)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Offer {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) (pc n : Nat) (fin : Bool) : Prop where
  active : Active a t pc
  header : t.regs.rax = (headerWord a.b.q fit)
  count : t.regs.rdx = (BitVec.ofNat 64 n)
  flag : t.regs.rsi = (finWord fin)

theorem compareCount (e : Loaded l a) {fit : representable a.b.q} (space : Space a fit s)
    (ok : overhead a.b.q fit ≤ a.b.q.room) :
    ∃ t, Path engine os.profile a.b (countLog a.b) s t ∧
      Offer a fit t (if a.b.q.count ≤ spare a.b.q fit then 227 else 213) a.b.q.count a.b.q.fin ∧
      t.regs.rcx = (spareWord a.b.q fit) ∧
      bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have h := space.active
  rw [if_neg (Nat.not_lt.mpr ok)] at h
  have available := space.available ok
  have vals := h.bank.requestWords g e.fields (fun _ valid => Quic.TPWrite.X86_64.read_word _ _ valid)
  have hit8 : inside a.b.args (a.b.request+8) 8 := g.requestRead (d := 8) (by decide)
  have hit16 : inside a.b.args (a.b.request+16) 8 := g.requestRead (d := 16) (by decide)
  have bound : (countWord a.b.q).toNat = a.b.q.count := by
    rw [countWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt vals.bounded]
  have amount : s.mem.readSize .q (s.regs.r13+16) = countWord a.b.q := by
    rw [h.request,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.args hit16)]
    exact vals.count
  have flag : s.mem.readSize .q (s.regs.r13+8) = finWord a.b.q.fin := by
    rw [h.request,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.args hit8)]
    exact vals.fin
  have r0 := at_inst200 (s := s) e h.frame h.live h.pc
  let u := inst200 s
  have p1 : u.rip = a.b.entry+204 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst204 (s := u) e h.frame h.live p1
  let v := inst204 u
  have p2 : v.rip = a.b.entry+208 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst208 (s := v) e h.frame h.live p2
  let w := inst208 v
  have p3 : w.rip = a.b.entry+211 := by
    change v.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst211 (s := w) e h.frame h.live p3
  have path : Path engine os.profile a.b (countLog a.b) s (inst211 w) := by
    have p0 : s.rip = a.b.entry+200 := h.pc
    have req : u.regs.r13 = a.b.request := h.request
    simpa [countLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,p2,p3,h.request,req] using
      r0.append (r1.append (r2.append r3))
  have carry : Cc.ae.eval w.flags = decide (a.b.q.count ≤ spare a.b.q fit) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.r13+16)) v.flags) = _
    rw [unsignedCarry,available,amount,bound,spareNat]
  rw [inst211,carry] at path
  by_cases enough : a.b.q.count ≤ spare a.b.q fit
  · have pc : w.rip+2+14 = a.b.entry+227 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+227) = true :=
      (e.executable _ (g.site (d := 227) (by rw [size os];decide))).2
    simp only [enough,decide_true,if_true,pc,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,⟨⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.direction,h.ambient⟩,space.header,amount,flag⟩,available,rfl⟩
  · have pc : w.rip+2 = a.b.entry+213 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    simp only [enough,decide_false,Bool.false_eq_true,if_false,pc] at path ⊢
    exact ⟨_,path,⟨⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.direction,h.ambient⟩,space.header,amount,flag⟩,available,rfl⟩

end Quic.StreamFrame.X86_64
