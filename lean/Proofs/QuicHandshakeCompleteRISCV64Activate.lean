import Proofs.QuicHandshakeCompleteRISCV64Select

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

structure Activated (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 70
  base : HasWord s 10 (buffers a).state
  firstWord : getLocal (buffers a) (bytes a s) 0 = conn a
  scratch : Scratch s
  mode : HasWord s 6 (role a)
  view : View (buffers a) (arena a s) (activate (arena a a.initial) (index a))

structure Direct (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 84
  view : View (buffers a) (arena a s) (activate (arena a a.initial) (index a))

def commitTrace (a : Invocation) : List Event :=
  let p := buffers a
  [event p 60 [(.write,connection a + 72,8)],
   event p 64,
   event p 66 [(.write,connection a + 8,8)]]

theorem commit_run (e : Loaded l a) (h : Selected a s) :
    ∃ t, Steps (buffers a).entry (commitTrace a) s t ∧ Activated a t := by
  let p := buffers a
  have entry : p.entry = l.actualEntry := buffer_entry e
  have pc0 : At (a := a) l s 60 := ⟨by rw [← entry]; exact h.pc,h.fixed.1⟩
  have f : Field p (connection a + 72) (index a + 72) := conn_field a 72 (by decide) (by decide)
  have d : Field p (connection a + 8) (index a + 8) := conn_field a 8 (by decide) (by decide)
  have write1 : canWrite p (connection a + 72) 8 := ⟨Or.inr (Or.inr rfl),f.aligned e.geometry,Or.inl (f.area e.geometry)⟩
  have ob1 : observe (address l.actualEntry 60) 60 s = event p 60 [(.write,connection a + 72,8)] := by
    have val : s.regs.get? .x9 = some (connection a) := h.connPtr
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r1 := one_store8 (base := 9) (src := 5) e pc0 (by decide) (by decide) (by decide)
    (connection a) (chosen a) (connection a + 72) h.connPtr h.bits 72 rfl rfl write1 write1.2.1
  let s1 := storeStep l.actualEntry 60 s (a.physical (connection a + 72)) 8 ((chosen a : Address).setWidth (8*8))
  have pc1 : At (a := a) l s1 64 := r1.2
  rw [ob1] at r1
  have w1_2 : HasWord s1 2 (frame p) := store_keeps h.sp (by decide) (by decide)
  have w1_9 : HasWord s1 9 (connection a) := store_keeps h.connPtr (by decide) (by decide)
  have w1_10 : HasWord s1 10 (p.state) := store_keeps h.base (by decide) (by decide)
  have w1_25 : HasWord s1 25 (reg a.initial .x25) := store_keeps h.fixed.2.1 (by decide) (by decide)
  have w1_26 : HasWord s1 26 (reg a.initial .x26) := store_keeps h.fixed.2.2.1 (by decide) (by decide)
  have w1_27 : HasWord s1 27 (reg a.initial .x27) := store_keeps h.fixed.2.2.2 (by decide) (by decide)
  have w1_6 : HasWord s1 6 (role a) := store_keeps h.mode (by decide) (by decide)
  have mem1 : bytes a s1 = written (bytes a s) (connection a + 72) (chosen a) :=
    storeBytes (s := s) e (f.valid e.geometry) write1 60 (chosen a) rfl
  have fix1 : Fixed a s1 := ⟨pc1.frame,w1_25,w1_26,w1_27⟩
  obtain ⟨ctrl1,view1⟩ := Control.store (s := s) h.toControl e h.view f (chosen a) mem1 w1_2 fix1
  have frame1 : MemoryFrame p.ram.Contains (bytes a s) (bytes a s1) := by
    rw [mem1]
    exact MemoryFrame.store _ _ _ (f.area e.geometry)
  have local1 : getLocal p (bytes a s1) 0 = conn a :=
    (frame1.stack e.geometry (d := 112) (by decide)).trans h.firstWord
  have r2 := one_addi (src := 0) (dst := 5) e pc1 (by decide) (by decide) (by decide) 0 rfl 2 rfl
  let s2 := regStep l.actualEntry 64 s1 5 (2)
  have pc2 : At (a := a) l s2 66 := r2.2
  have w2_2 : HasWord s2 2 (frame p) := regStep_keeps w1_2 (by decide) (by decide) (by decide)
  have w2_9 : HasWord s2 9 (connection a) := regStep_keeps w1_9 (by decide) (by decide) (by decide)
  have w2_10 : HasWord s2 10 (p.state) := regStep_keeps w1_10 (by decide) (by decide) (by decide)
  have w2_25 : HasWord s2 25 (reg a.initial .x25) := regStep_keeps w1_25 (by decide) (by decide) (by decide)
  have w2_26 : HasWord s2 26 (reg a.initial .x26) := regStep_keeps w1_26 (by decide) (by decide) (by decide)
  have w2_27 : HasWord s2 27 (reg a.initial .x27) := regStep_keeps w1_27 (by decide) (by decide) (by decide)
  have w2_6 : HasWord s2 6 (role a) := regStep_keeps w1_6 (by decide) (by decide) (by decide)
  have w2_5 : HasWord s2 5 (2) := word_set (by decide) _
  have write3 : canWrite p (connection a + 8) 8 := ⟨Or.inr (Or.inr rfl),d.aligned e.geometry,Or.inl (d.area e.geometry)⟩
  have ob3 : observe (address l.actualEntry 66) 66 s2 = event p 66 [(.write,connection a + 8,8)] := by
    have val : s2.regs.get? .x9 = some (connection a) := w2_9
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r3 := one_store8 (base := 9) (src := 5) e pc2 (by decide) (by decide) (by decide)
    (connection a) (2) (connection a + 8) w2_9 w2_5 8 rfl rfl write3 write3.2.1
  let s3 := storeStep l.actualEntry 66 s2 (a.physical (connection a + 8)) 8 ((2 : Address).setWidth (8*8))
  have pc3 : At (a := a) l s3 70 := r3.2
  rw [ob3] at r3
  have w3_2 : HasWord s3 2 (frame p) := store_keeps w2_2 (by decide) (by decide)
  have w3_10 : HasWord s3 10 (p.state) := store_keeps w2_10 (by decide) (by decide)
  have w3_25 : HasWord s3 25 (reg a.initial .x25) := store_keeps w2_25 (by decide) (by decide)
  have w3_26 : HasWord s3 26 (reg a.initial .x26) := store_keeps w2_26 (by decide) (by decide)
  have w3_27 : HasWord s3 27 (reg a.initial .x27) := store_keeps w2_27 (by decide) (by decide)
  have w3_6 : HasWord s3 6 (role a) := store_keeps w2_6 (by decide) (by decide)
  have mem3 : bytes a s3 = written (bytes a s1) (connection a + 8) (2) :=
    storeBytes (s := s2) e (d.valid e.geometry) write3 66 (2) rfl
  have fix3 : Fixed a s3 := ⟨pc3.frame,w3_25,w3_26,w3_27⟩
  obtain ⟨ctrl3,view3⟩ := Control.store (s := s1) ctrl1 e view1 d (2) mem3 w3_2 fix3
  have frame3 : MemoryFrame p.ram.Contains (bytes a s1) (bytes a s3) := by
    rw [mem3]
    exact MemoryFrame.store _ _ _ (d.area e.geometry)
  have local3 : getLocal p (bytes a s3) 0 = conn a :=
    (frame3.stack e.geometry (d := 112) (by decide)).trans local1
  have path := ((r1.1.append r2.1).append r3.1)
  have route : Steps p.entry (commitTrace a) s s3 := by
    unfold commitTrace event
    dsimp only
    unfold event at path
    rw [entry] at path
    simp only [entry, buffer_entry e]
    exact path
  have hit : AtSite a s3 70 := by unfold AtSite; rw [buffer_entry e];exact pc3.pc
  refine ⟨s3,route,ctrl3,hit,w3_10,local3,h.scratch.storeStep.regStep.storeStep,w3_6,?_⟩
  rw [← commit_flags]
  exact view3

structure Routing (a : Invocation) (s : RAMMachine) : Prop where
  onServer : Server a → Prepared a s
  onClient : ¬ Server a → Direct a s

def routeTrace (p : Buffers) : List Event := [event p 70]

theorem route_run (e : Loaded l a) (h : Activated a s) :
    ∃ t, Steps (buffers a).entry (routeTrace (buffers a)) s t ∧
      Routing a t := by
  let p := buffers a
  have entry : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 70 := ⟨by rw [← entry];exact h.pc,h.fixed.1⟩
  have br := one_branch (lhs := 6) (rhs := 0) (target := 84) e pc (by decide)
    .eq 14 (role a) 0 (by decide) (by decide) h.mode rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  by_cases srv : Server a
  · simp only [decide_eq_false ((as_server a).mp srv),Bool.false_eq_true,if_false] at br
    have r1 := br
    let s1 := skipStep l.actualEntry 70 s
    have pc1 : At (a := a) l s1 74 := r1.2
    have w1_2 : HasWord s1 2 (frame p) := skip_keeps h.sp (by decide) (by decide)
    have w1_10 : HasWord s1 10 (p.state) := skip_keeps h.base (by decide) (by decide)
    have w1_25 : HasWord s1 25 (reg a.initial .x25) := skip_keeps h.fixed.2.1 (by decide) (by decide)
    have w1_26 : HasWord s1 26 (reg a.initial .x26) := skip_keeps h.fixed.2.2.1 (by decide) (by decide)
    have w1_27 : HasWord s1 27 (reg a.initial .x27) := skip_keeps h.fixed.2.2.2 (by decide) (by decide)
    have hit : AtSite a s1 74 := by unfold AtSite;rw [buffer_entry e];exact pc1.pc
    refine ⟨s1,?_,?_⟩
    · unfold routeTrace event
      rw [buffer_entry e]
      exact br.1
    · refine ⟨fun _ => ?_,fun h => False.elim (h srv)⟩
      exact ⟨⟨w1_2,⟨pc1.frame,w1_25,w1_26,w1_27⟩,h.saved,h.writes⟩,
        hit,w1_10,h.firstWord,h.scratch.skipStep,h.view⟩
  · have zero : role a = 0 := Classical.byContradiction fun ne => srv ((as_server a).mpr ne)
    simp only [zero,decide_true,if_true] at br
    have r1 := br
    let s1 := jumpStep l.actualEntry 70 s (address l.actualEntry 84)
    have pc1 : At (a := a) l s1 84 := r1.2
    have w1_2 : HasWord s1 2 (frame p) := jump_keeps h.sp (by decide) (by decide)
    have w1_10 : HasWord s1 10 (p.state) := jump_keeps h.base (by decide) (by decide)
    have w1_25 : HasWord s1 25 (reg a.initial .x25) := jump_keeps h.fixed.2.1 (by decide) (by decide)
    have w1_26 : HasWord s1 26 (reg a.initial .x26) := jump_keeps h.fixed.2.2.1 (by decide) (by decide)
    have w1_27 : HasWord s1 27 (reg a.initial .x27) := jump_keeps h.fixed.2.2.2 (by decide) (by decide)
    have hit : AtSite a s1 84 := by unfold AtSite;rw [buffer_entry e];exact pc1.pc
    refine ⟨s1,?_,?_⟩
    · unfold routeTrace event
      rw [buffer_entry e]
      exact br.1
    · refine ⟨fun h => False.elim (srv h),fun _ => ?_⟩
      exact ⟨⟨w1_2,⟨pc1.frame,w1_25,w1_26,w1_27⟩,h.saved,h.writes⟩,
        hit,h.view⟩

def activateTrace (a : Invocation) := selectTrace a ++ (commitTrace a ++ routeTrace (buffers a))

set_option maxHeartbeats 240000 in
theorem activate_run (e : Loaded l a) (h : Tested a s) :
    ∃ t, Steps (buffers a).entry (activateTrace a) s t ∧
      Routing a t := by
  obtain ⟨u,r1,h1⟩ := select_run e h
  obtain ⟨v,r2,h2⟩ := commit_run e h1
  obtain ⟨t,obj⟩ := route_run e h2
  unfold activateTrace
  exact ⟨t,r1.append (r2.append obj.1),obj.2⟩

end Quic.HandshakeComplete.Machine.RISCV64
