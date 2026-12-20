import Proofs.QuicAppFramesX86LookupSites

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 1300000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu} {n : Nat}

def testIndexLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+867,5,[(.read,cell p b 64,8)]⟩,
   ⟨b.entry+872,4,[]⟩,
   ⟨b.entry+876,6,[]⟩]

theorem testIndexScope (e : Loaded l a) {m : Bytes} {index : Address}
    (bank : Installed os.profile a.b m (bytes s.mem) ((64,index)::dataSlots a)) :
    Scoped os.profile a.b (testIndexLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 867)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 64,8)) (bank.cellRead g (i := 64) (w := index) List.mem_cons_self))) ?_
  refine Scoped.cons (g.observed (d := 872)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 876)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem testIndex (e : Loaded l a) (h : Active a s 867 n) {index : Address}
    {m : Bytes} (bank : Installed os.profile a.b m (bytes s.mem) ((64,index)::dataSlots a)) :
    ∃ t, Path engine os.profile a.b (testIndexLog os.profile a.b) s t ∧
      t.mem = s.mem ∧ t.regs.rdi = index ∧
      Active a t (if index = 0xffffffffffffffff then 1023 else 882) n := by
  have p0 : s.rip = a.b.entry + 867 := h.pc
  have loc : s.regs.rsp+64 = cell os.profile a.b 64 := by rw [h.sp];rfl
  have hit : (64,index) ∈ (64,index)::dataSlots a := List.mem_cons_self
  have value : s.mem.readSize .q (s.regs.rsp+64) = index := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (bank.cellValid e.geometry hit)]
    exact bank.value _ _ hit
  let u2 := inst867 s
  have r0 := at_inst867 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+64,8)]⟩] s u2 at r0
  rw [p0,loc] at r0
  have p2 : u2.rip = a.b.entry + 872 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  let u3 := inst872 u2
  have r2 := at_inst872 (s := u2) e h.frame h.live p2
  have p3 : u3.rip = a.b.entry + 876 := by
    change u2.rip + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst876 (s := u3) e h.frame h.live p3
  have path : Path engine os.profile a.b (testIndexLog os.profile a.b) s (inst876 u3) := by
    simpa [testIndexLog,observe,p2,p3] using r0.append (r2.append r3)
  have branch : Cc.e.eval u3.flags = decide (index = 0xffffffffffffffff) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+64)) 18446744073709551615 s.flags) = _
    rw [cmpEq,value]
  rw [inst876,branch] at path
  by_cases chosen : index = 0xffffffffffffffff
  · have target : u3.rip+6+141 = a.b.entry+1023 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1023) = true :=
      (e.executable _ (e.geometry.site (d := 1023) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u3.rip+6 = a.b.entry+882 := by rw [p3,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,value,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.AppFrames.X86_64
