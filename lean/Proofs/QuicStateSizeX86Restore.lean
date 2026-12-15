import Proofs.QuicStateSizeX86Result
import Proofs.QuicStateSizeX86Enter

namespace Quic.StateSize.X86_64
open X86 Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.Layout.Registered (Observation)
open Quic.Layout.X86_64 (OS byteAt nonvolatile ambient)
open Quic.StateSize.Registered hiding Operand
open Quic.StreamDropRx.Registered (readsImage)
open Quic.HeapFree.X86_64 (addr)
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (atPC write cmp sum logic store)
open Quic.StreamDropRx.X86_64 (MemoryFrame address_inside)
open Quic.HeapAlloc.Registered (offset_nat)
variable {os : OS} {l : Load os.profile} {a : Invocation os}

def popPlan : List Site :=
  [⟨60, 4, .none⟩,
    ⟨64, 2, .stack false 96 8⟩,
    ⟨66, 2, .stack false 104 8⟩,
    ⟨68, 2, .stack false 112 8⟩,
    ⟨70, 2, .stack false 120 8⟩,
    ⟨72, 1, .stack false 128 8⟩,
    ⟨73, 1, .stack false 136 8⟩,
    ⟨74, 1, .stack false 144 8⟩]

theorem restore (e : Entry os l a) (u : Cpu) (pc : u.rip = addr l.actualEntry 60)
    (sp : u.regs.rsp = addr (work a.cpu) 8) (live : u.ms = none)
    (env : ambient u = ambient a.cpu) (mem : u.mem = finalMem l.actualEntry a.cpu) :
    ∃ t, Fetched l.actualEntry u (popPlan.map (Site.event os.profile (buffers l a))) t ∧
      t.mem = finalMem l.actualEntry a.cpu ∧ t.regs.rax = u.regs.rax ∧ savedFrame a.cpu t := by
  let b := l.actualEntry
  let s := a.cpu
  have ss : stackSize os.profile = 144 := by cases os <;> rfl
  have f : MemoryFrame (allowed a.cpu) a.cpu.mem u.mem := by rw [mem]; exact finalSafe e
  let u18 := atPC b 64 (write (sum u u.regs.rsp 88) .rsp (addr (work s) 96))
  have h17 : Fetched b u [Site.event os.profile (buffers l a) ⟨60,4,.none⟩] u18 := by
    refine each (u := u) e 60 (by decide) pc live f (by intro h; contradiction) ?_ ?_
    · have plus : u.regs.rsp + 88 = addr (work s) 96 := by rw [sp]; unfold addr s; bv_omega
      exact congrArg (fun v => atPC b 64 (write (sum u u.regs.rsp 88) .rsp v)) plus
    · change Observation.mk u.rip [⟨.fetch,u.rip,4⟩] [] [] = _
      rw [pc]; rfl
  let u19 : Cpu := { u with regs := { u.regs with rsp := addr (work s) 104, r15 := s.regs.r15 }, rip := addr b 66, flags := u18.flags }
  have h18 : Fetched b u18 [Site.event os.profile (buffers l a) ⟨64,2,.stack false 96 8⟩] u19 := by
    have plus : addr (work s) 96 + 8 = addr (work s) 104 := by unfold addr work; bv_omega
    have read : u.mem.readSize .q (addr (work s) 96) = s.regs.r15 := by
      rw [mem]; exact (popRead e 96 (by decide) (by decide)).trans (slot96 b s)
    refine each (u := u18) e 64 (by decide) rfl live f (by intro h; contradiction) ?_ ?_
    · change atPC b 66 (write (write u18 .rsp (addr (work s) 96+8)) .r15
        (u.mem.readSize .q (addr (work s) 96))) = _
      rw [read,plus] <;> rfl
    · change Observation.mk (addr b 64) [⟨.fetch,addr b 64,2⟩] [⟨.read,addr (work s) 96,8⟩] [] = _
      simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  let u20 : Cpu := { u with regs := { u.regs with rsp := addr (work s) 112, r14 := s.regs.r14, r15 := s.regs.r15 }, rip := addr b 68, flags := u18.flags }
  have h19 : Fetched b u19 [Site.event os.profile (buffers l a) ⟨66,2,.stack false 104 8⟩] u20 := by
    have plus : addr (work s) 104 + 8 = addr (work s) 112 := by unfold addr work; bv_omega
    have read : u.mem.readSize .q (addr (work s) 104) = s.regs.r14 := by
      rw [mem]; exact (popRead e 104 (by decide) (by decide)).trans (slot104 b s)
    refine each (u := u19) e 66 (by decide) rfl live f (by intro h; contradiction) ?_ ?_
    · change atPC b 68 (write (write u19 .rsp (addr (work s) 104+8)) .r14
        (u.mem.readSize .q (addr (work s) 104))) = _
      rw [read,plus] <;> rfl
    · change Observation.mk (addr b 66) [⟨.fetch,addr b 66,2⟩] [⟨.read,addr (work s) 104,8⟩] [] = _
      simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  let u21 : Cpu := { u with regs := { u.regs with rsp := addr (work s) 120, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }, rip := addr b 70, flags := u18.flags }
  have h20 : Fetched b u20 [Site.event os.profile (buffers l a) ⟨68,2,.stack false 112 8⟩] u21 := by
    have plus : addr (work s) 112 + 8 = addr (work s) 120 := by unfold addr work; bv_omega
    have read : u.mem.readSize .q (addr (work s) 112) = s.regs.r13 := by
      rw [mem]; exact (popRead e 112 (by decide) (by decide)).trans (slot112 b s)
    refine each (u := u20) e 68 (by decide) rfl live f (by intro h; contradiction) ?_ ?_
    · change atPC b 70 (write (write u20 .rsp (addr (work s) 112+8)) .r13
        (u.mem.readSize .q (addr (work s) 112))) = _
      rw [read,plus] <;> rfl
    · change Observation.mk (addr b 68) [⟨.fetch,addr b 68,2⟩] [⟨.read,addr (work s) 112,8⟩] [] = _
      simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  let u22 : Cpu := { u with regs := { u.regs with rsp := addr (work s) 128, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }, rip := addr b 72, flags := u18.flags }
  have h21 : Fetched b u21 [Site.event os.profile (buffers l a) ⟨70,2,.stack false 120 8⟩] u22 := by
    have plus : addr (work s) 120 + 8 = addr (work s) 128 := by unfold addr work; bv_omega
    have read : u.mem.readSize .q (addr (work s) 120) = s.regs.r12 := by
      rw [mem]; exact (popRead e 120 (by decide) (by decide)).trans (slot120 b s)
    refine each (u := u21) e 70 (by decide) rfl live f (by intro h; contradiction) ?_ ?_
    · change atPC b 72 (write (write u21 .rsp (addr (work s) 120+8)) .r12
        (u.mem.readSize .q (addr (work s) 120))) = _
      rw [read,plus] <;> rfl
    · change Observation.mk (addr b 70) [⟨.fetch,addr b 70,2⟩] [⟨.read,addr (work s) 120,8⟩] [] = _
      simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  let u23 : Cpu := { u with regs := { u.regs with rsp := addr (work s) 136, rbp := s.regs.rbp, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }, rip := addr b 73, flags := u18.flags }
  have h22 : Fetched b u22 [Site.event os.profile (buffers l a) ⟨72,1,.stack false 128 8⟩] u23 := by
    have plus : addr (work s) 128 + 8 = addr (work s) 136 := by unfold addr work; bv_omega
    have read : u.mem.readSize .q (addr (work s) 128) = s.regs.rbp := by
      rw [mem]; exact (popRead e 128 (by decide) (by decide)).trans (slot128 b s)
    refine each (u := u22) e 72 (by decide) rfl live f (by intro h; contradiction) ?_ ?_
    · change atPC b 73 (write (write u22 .rsp (addr (work s) 128+8)) .rbp
        (u.mem.readSize .q (addr (work s) 128))) = _
      rw [read,plus] <;> rfl
    · change Observation.mk (addr b 72) [⟨.fetch,addr b 72,1⟩] [⟨.read,addr (work s) 128,8⟩] [] = _
      simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  let u24 : Cpu := { u with regs := { u.regs with rsp := s.regs.rsp, rbx := s.regs.rbx, rbp := s.regs.rbp, r12 := s.regs.r12, r13 := s.regs.r13, r14 := s.regs.r14, r15 := s.regs.r15 }, rip := addr b 74, flags := u18.flags }
  have h23 : Fetched b u23 [Site.event os.profile (buffers l a) ⟨73,1,.stack false 136 8⟩] u24 := by
    have plus : addr (work s) 136 + 8 = s.regs.rsp := by unfold addr work; bv_omega
    have read : u.mem.readSize .q (addr (work s) 136) = s.regs.rbx := by
      rw [mem]; exact (popRead e 136 (by decide) (by decide)).trans (slot136 b s)
    refine each (u := u23) e 73 (by decide) rfl live f (by intro h; contradiction) ?_ ?_
    · change atPC b 74 (write (write u23 .rsp (addr (work s) 136+8)) .rbx
        (u.mem.readSize .q (addr (work s) 136))) = _
      rw [read,plus] <;> rfl
    · change Observation.mk (addr b 73) [⟨.fetch,addr b 73,1⟩] [⟨.read,addr (work s) 136,8⟩] [] = _
      simp [Site.event,buffers,stackBase,ss,addr,b,work,s]

  let t := scalar b u24 74
  have link : u.mem.readSize .q s.regs.rsp = resume l := by rw [mem]; exact returnRead e
  have h24 : Fetched b u24 [Site.event os.profile (buffers l a) ⟨74,1,.stack false 144 8⟩] t := by
    refine each (u := u24) e 74 (by decide) rfl live f (fun _ => link) rfl ?_
    change Observation.mk (addr b 74) [⟨.fetch,addr b 74,1⟩] [⟨.read,s.regs.rsp,8⟩] [] = _
    simp [Site.event,buffers,stackBase,ss,addr,b,s]; bv_omega
  exact ⟨t,h17.append (h18.append (h19.append (h20.append (h21.append (h22.append (h23.append (h24))))))),
    mem,rfl,link.trans e.ret.symm,rfl,live,rfl,env⟩

end Quic.StateSize.X86_64
