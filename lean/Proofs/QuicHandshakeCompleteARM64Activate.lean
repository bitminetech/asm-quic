import Proofs.QuicHandshakeCompleteARM64Select

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

structure Activated (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s 84
  base : reg s 0 = (buffers a).state
  raw : reg s 12 = conn a
  mode : reg s 10 = role a
  view : View (buffers a) (arena a s) (activate (arena a a.initial) (index a))

structure Direct (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : AtSite a s 104
  view : View (buffers a) (arena a s) (activate (arena a a.initial) (index a))

def commitTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨p.entry+72,4,[(.write,connection a + 72,8)]⟩,
   ⟨p.entry+76,4,[]⟩,
   ⟨p.entry+80,4,[(.write,connection a + 8,8)]⟩]

theorem commit_run (e : Loaded l a) (h : Selected a s) :
    ∃ t, Steps (buffers a).entry (commitTrace a) s t ∧ Activated a t := by
  let p := buffers a
  have image := h.image e
  have f : Field p (connection a + 72) (index a + 72) := conn_field a 72 (by decide) (by decide)
  have d : Field p (connection a + 8) (index a + 8) := conn_field a 8 (by decide) (by decide)
  let u1 := scalar s 18
  have pcu1 : u1.pc = p.entry + 76 := by
    change s.pc + 4 = _
    have before : s.pc = p.entry + 72 := h.pc
    rw [before,BitVec.add_assoc]; rfl
  let u2 := scalar u1 19
  have pcu2 : u2.pc = p.entry + 80 := by
    change u1.pc + 4 = _
    have before : u1.pc = p.entry + 76 := pcu1
    rw [before,BitVec.add_assoc]; rfl
  let t := scalar u2 20
  have pct : t.pc = p.entry + 84 := by
    change u2.pc + 4 = _
    have before : u2.pc = p.entry + 80 := pcu2
    rw [before,BitVec.add_assoc]; rfl
  have gw : Grant s 18 := by
    change s.mem.canWrite (reg s 19+72) 8 = true
    rw [h.connPtr,h.writes.writeable]
    exact e.writable _ _ (.inl (f.area e.geometry))
  have mem1 : u1.mem = s.mem.write64 (connection a+72) (chosen a) := by
    change s.mem.write64 (reg s 19 + 72) (reg s 9) = _
    rw [h.connPtr,h.bits]
  obtain ⟨c,v⟩ := Control.store h.toControl e h.view f (chosen a) mem1 h.running h.sp h.fixed
  have gd : Grant u2 20 := by
    change u1.mem.canWrite (reg s 19+8) 8 = true
    rw [h.connPtr,c.writes.writeable]
    exact e.writable _ _ (.inl (d.area e.geometry))
  have path := scalarStep (s := s) ⟨18,by decide⟩ image h.running h.pc gw
    (scalarStep (s := u1) ⟨19,by decide⟩ (c.image e) h.running pcu1 trivial
    (scalarStep (s := u2) ⟨20,by decide⟩ (c.image e) h.running pcu2 gd
    (.stop t)))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 9 (2)).read j = _
    have n9 : j ≠ 9#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n9]
  have mem2 : t.mem = u1.mem.write64 (connection a+8) 2 := by
    change u1.mem.write64 (reg s 19+8) 2 = _
    rw [h.connPtr]
  obtain ⟨ctrl,view⟩ := Control.store c e v d 2 mem2 h.running h.sp fixed
  refine ⟨t,?_,ctrl,pct,h.base,h.raw,h.mode,?_⟩
  · have ptr : reg u2 19 = connection a := h.connPtr
    simpa only [commitTrace,observe,h.connPtr,ptr] using path
  · rw [← commit_flags];exact view

structure Routing (a : Invocation os) (s : State) : Prop where
  onServer : Server a → Prepared a s
  onClient : ¬ Server a → Direct a s

def routeTrace (p : Buffers) : List Event := [⟨p.entry+84,4,[]⟩]

theorem route_run (e : Loaded l a) (h : Activated a s) :
    ∃ t, Steps (buffers a).entry (routeTrace (buffers a)) s t ∧
      Routing a t := by
  let p := buffers a
  have path := scalarStep (s := s) ⟨21,by decide⟩ (h.image e) h.running h.pc trivial (.stop _)
  have step : scalar s 21 = (if role a = 0 then s.setPC (s.pc+20) else s.advancePC) := by
    rw [← h.mode]
    change (program 0).evalInst (.cbz .W64 false (.gpr 10) 20) s =
      (if s.readReg64 (.gpr 10) = 0 then s.setPC (s.pc+20) else s.advancePC)
    simp [Program.evalInst,execInstWithSvc,State.readReg]
  rw [step] at path
  have pc : s.pc = p.entry + 84 := h.pc
  by_cases srv : Server a
  · rw [if_neg ((as_server a).mp srv)] at path
    refine ⟨s.advancePC,path,?_⟩
    refine ⟨fun _ => ?_,fun h => False.elim (h srv)⟩
    refine ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.base,h.raw,h.view⟩
    change s.pc + 4 = p.entry + 88
    rw [pc,BitVec.add_assoc]; rfl
  · have zero : role a = 0 := Classical.byContradiction fun ne => srv ((as_server a).mpr ne)
    rw [if_pos zero] at path
    refine ⟨s.setPC (s.pc+20),path,?_⟩
    refine ⟨fun h => False.elim (srv h),fun _ => ?_⟩
    refine ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.view⟩
    change s.pc + 20 = p.entry + 104
    rw [pc,BitVec.add_assoc]; rfl

def activateTrace (a : Invocation os) := selectTrace a ++ (commitTrace a ++ routeTrace (buffers a))

set_option maxHeartbeats 240000 in
theorem activate_run (e : Loaded l a) (h : Tested a s) :
    ∃ t, Steps (buffers a).entry (activateTrace a) s t ∧
      Routing a t := by
  obtain ⟨u,r1,h1⟩ := select_run e h
  obtain ⟨v,r2,h2⟩ := commit_run e h1
  obtain ⟨t,obj⟩ := route_run e h2
  unfold activateTrace
  exact ⟨t,r1.append (r2.append obj.1),obj.2⟩

end Quic.HandshakeComplete.Machine.ARM64
