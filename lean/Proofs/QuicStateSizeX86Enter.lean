import Proofs.QuicStateSizeX86Setup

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

open Quic.CloseTimer.X86_64 (read_write_word)

theorem each {u : Cpu} {t : Cpu} {event : Observation} (e : Entry os l a)
    (off : Nat) (mem : off ∈ x86Sites) (pc : u.rip = addr l.actualEntry off)
    (live : u.ms = none) (f : MemoryFrame (allowed a.cpu) a.cpu.mem u.mem)
    (ret : off = 74 → u.mem.readSize .q u.regs.rsp = resume l)
    (eval : scalar l.actualEntry u off = t)
    (seen : observe u (listedInstr off) = event) :
    Fetched l.actualEntry u [event] t := by
  rw [← eval,← seen]
  exact retire _ mem pc live (stepAt e) (fun _ => callAt e)
    (fun h => by rw [ret h]; exact backAt e) (activeImage e f)

theorem preRun (e : Entry os l a) :
    Fetched l.actualEntry a.cpu (prePlan.map (Site.event os.profile (buffers l a)))
      (child l.actualEntry a.cpu) := by
  let b := l.actualEntry
  let s := a.cpu
  have ss : stackSize os.profile = 144 := by cases os <;> rfl
  have h0 : Fetched b (pre0 b s) [Site.event os.profile (buffers l a) ⟨0,1,.stack true 136 8⟩] (pre1 b s) := by
    refine each (u := (pre0 b s)) e 0 (by decide) (by change a.cpu.rip = _; rw [e.pc,addr]; simp) e.live
      ((preSafe0 b s).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep0 b s) ?_
    have hit : s.regs.rsp - 8 = (addr (work s) 136) := by unfold addr work; bv_omega
    change Observation.mk (a.cpu.rip) [⟨.fetch,(a.cpu.rip),1⟩] [] [⟨.write,s.regs.rsp - 8,8⟩] = _
    rw [e.pc,hit]
    simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  have h1 : Fetched b (pre1 b s) [Site.event os.profile (buffers l a) ⟨1,1,.stack true 128 8⟩] (pre2 b s) := by
    refine each (u := (pre1 b s)) e 1 (by decide) rfl e.live
      ((preSafe1 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep1 b s) ?_
    have hit : (addr (work s) 136) - 8 = (addr (work s) 128) := by unfold addr work; bv_omega
    change Observation.mk (addr b 1) [⟨.fetch,(addr b 1),1⟩] [] [⟨.write,(addr (work s) 136) - 8,8⟩] = _
    rw [hit]
    simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  have h2 : Fetched b (pre2 b s) [Site.event os.profile (buffers l a) ⟨2,2,.stack true 120 8⟩] (pre3 b s) := by
    refine each (u := (pre2 b s)) e 2 (by decide) rfl e.live
      ((preSafe2 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep2 b s) ?_
    have hit : (addr (work s) 128) - 8 = (addr (work s) 120) := by unfold addr work; bv_omega
    change Observation.mk (addr b 2) [⟨.fetch,(addr b 2),2⟩] [] [⟨.write,(addr (work s) 128) - 8,8⟩] = _
    rw [hit]
    simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  have h3 : Fetched b (pre3 b s) [Site.event os.profile (buffers l a) ⟨4,2,.stack true 112 8⟩] (pre4 b s) := by
    refine each (u := (pre3 b s)) e 4 (by decide) rfl e.live
      ((preSafe3 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep3 b s) ?_
    have hit : (addr (work s) 120) - 8 = (addr (work s) 112) := by unfold addr work; bv_omega
    change Observation.mk (addr b 4) [⟨.fetch,(addr b 4),2⟩] [] [⟨.write,(addr (work s) 120) - 8,8⟩] = _
    rw [hit]
    simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  have h4 : Fetched b (pre4 b s) [Site.event os.profile (buffers l a) ⟨6,2,.stack true 104 8⟩] (pre5 b s) := by
    refine each (u := (pre4 b s)) e 6 (by decide) rfl e.live
      ((preSafe4 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep4 b s) ?_
    have hit : (addr (work s) 112) - 8 = (addr (work s) 104) := by unfold addr work; bv_omega
    change Observation.mk (addr b 6) [⟨.fetch,(addr b 6),2⟩] [] [⟨.write,(addr (work s) 112) - 8,8⟩] = _
    rw [hit]
    simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  have h5 : Fetched b (pre5 b s) [Site.event os.profile (buffers l a) ⟨8,2,.stack true 96 8⟩] (pre6 b s) := by
    refine each (u := (pre5 b s)) e 8 (by decide) rfl e.live
      ((preSafe5 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep5 b s) ?_
    have hit : (addr (work s) 104) - 8 = (addr (work s) 96) := by unfold addr work; bv_omega
    change Observation.mk (addr b 8) [⟨.fetch,(addr b 8),2⟩] [] [⟨.write,(addr (work s) 104) - 8,8⟩] = _
    rw [hit]
    simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  have h6 : Fetched b (pre6 b s) [Site.event os.profile (buffers l a) ⟨10,4,.none⟩] (pre7 b s) := by
    refine each (u := (pre6 b s)) e 10 (by decide) rfl e.live
      ((preSafe6 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep6 b s) ?_
    rfl
  have h7 : Fetched b (pre7 b s) [Site.event os.profile (buffers l a) ⟨14,3,.none⟩] (pre8 b s) := by
    refine each (u := (pre7 b s)) e 14 (by decide) rfl e.live
      ((preSafe7 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep7 b s) ?_
    rfl
  have h8 : Fetched b (pre8 b s) [Site.event os.profile (buffers l a) ⟨17,5,.none⟩] (pre9 b s) := by
    refine each (u := (pre8 b s)) e 17 (by decide) rfl e.live
      ((preSafe8 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep8 b s) ?_
    rfl
  have h9 : Fetched b (pre9 b s) [Site.event os.profile (buffers l a) ⟨22,5,.none⟩] (pre10 b s) := by
    refine each (u := (pre9 b s)) e 22 (by decide) rfl e.live
      ((preSafe9 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep9 b s) ?_
    rfl
  have h10 : Fetched b (pre10 b s) [Site.event os.profile (buffers l a) ⟨27,7,.stack true 40 8⟩] (pre11 b s) := by
    refine each (u := (pre10 b s)) e 27 (by decide) rfl e.live
      ((preSafe10 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep10 b s) ?_
    simp [observe,listedInstr,Ea.addr,Ea.offset,Cpu.getReg,Regs.get,Site.event,stackBase,ss,buffers,pre10,atPC,addr,b,s,work,BitVec.add_assoc,Size.bytes]
  have h11 : Fetched b (pre11 b s) [Site.event os.profile (buffers l a) ⟨34,8,.stack true 48 8⟩] (pre12 b s) := by
    refine each (u := (pre11 b s)) e 34 (by decide) rfl e.live
      ((preSafe11 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep11 b s) ?_
    simp [observe,listedInstr,Ea.addr,Ea.offset,Cpu.getReg,Regs.get,Site.event,stackBase,ss,buffers,pre11,atPC,addr,b,s,work,BitVec.add_assoc,Size.bytes]
  have h12 : Fetched b (pre12 b s) [Site.event os.profile (buffers l a) ⟨42,5,.stack true 0 8⟩] (pre13 b s) := by
    refine each (u := (pre12 b s)) e 42 (by decide) rfl e.live
      ((preSafe12 e).weaken (fun _ h => Or.inl h)) (by intro h; contradiction) (preStep12 b s) ?_
    have hit : (addr (work s) 8) - 8 = (addr (work s) 0) := by unfold addr work; bv_omega
    change Observation.mk (addr b 42) [⟨.fetch,(addr b 42),5⟩] [] [⟨.write,(addr (work s) 8) - 8,8⟩] = _
    rw [hit]
    simp [Site.event,buffers,stackBase,ss,addr,b,work,s]
  exact h0.append (h1.append (h2.append (h3.append (h4.append (h5.append (h6.append (h7.append (h8.append (h9.append (h10.append (h11.append (h12))))))))))))

theorem prepared (e : Entry os l a) :
    (registered os).enter l a (prePlan.map (Site.event os.profile (buffers l a))) (child l.actualEntry a.cpu) := by
  refine ⟨preRun e,(locations e).1.symm,?_⟩
  intro ev hit eq
  obtain ⟨site,h,rfl⟩ := List.mem_map.mp hit
  have lim : ∀ x ∈ prePlan, x.offset < 75 := by decide +kernel
  apply e.geometry.distinct _ (textAt e (lim site h))
  have same : addr l.actualEntry site.offset = a.child.actualEntry := by
    cases site with
    | mk off size data => cases data <;> simp [Site.event,buffers,addr] at eq ⊢ <;> first | exact eq | split at eq <;> exact eq
  rw [same,embedded e]
  exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < Quic.Layout.Registered.x86Image.length; decide +kernel)⟩

end Quic.StateSize.X86_64
