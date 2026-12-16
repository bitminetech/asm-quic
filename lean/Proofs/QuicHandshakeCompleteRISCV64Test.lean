import Proofs.QuicHandshakeCompleteRISCV64Request
import Proofs.QuicHandshakeCompleteBits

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

def flags (a : Invocation) := flagsWord (arena a a.initial) (index a)
def role (a : Invocation) := roleWord (arena a a.initial) (index a)
def chosen (a : Invocation) := completed (arena a a.initial) (index a)
abbrev Server (a : Invocation) := server (arena a a.initial) (index a)

theorem as_server (a : Invocation) : Server a ↔ role a ≠ 0 := is_server

theorem conn_field (a : Invocation) (d : Nat) (fit : d+8 ≤ 2520) (al : d%8 = 0) :
    Field (buffers a) (connection a + BitVec.ofNat 64 d) (index a + d) :=
  Input.connField (mem := bytes a a.initial) (p := buffers a) a.input d fit al

structure Tested (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 52
  base : HasWord s 10 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  firstWord : getLocal (buffers a) (bytes a s) 0 = conn a
  scratch : Scratch s
  bits : HasWord s 5 (flags a ||| 18)
  mode : HasWord s 6 (role a)
  view : View (buffers a) (arena a s) (staged (arena a a.initial) (index a))

def testTrace (a : Invocation) : List Event :=
  let p := buffers a
  [event p 40 [(.read,connection a + 72,8)],
   event p 44,
   event p 48 [(.read,connection a + 16,8)]]

theorem test_run (e : Loaded l a) (h : Staged a s) :
    ∃ t, Steps (buffers a).entry (testTrace a) s t ∧ Tested a t := by
  let p := buffers a
  have entry : p.entry = l.actualEntry := buffer_entry e
  have pc0 : At (a := a) l s 40 := ⟨by rw [← entry]; exact h.pc,h.fixed.1⟩
  have f : Field p (connection a + 72) (index a + 72) := conn_field a 72 (by decide) (by decide)
  have r : Field p (connection a + 16) (index a + 16) := conn_field a 16 (by decide) (by decide)
  have old : Handshake (arena a a.initial) p.extent (index a) := a.input
  have fv := prior_word h.view e f
  rw [staged_word old 72 (by decide)] at fv
  have scope0 : canRead p (connection a + 72) 8 := ⟨Or.inr (Or.inr (Or.inr rfl)),f.aligned e.geometry,Or.inl (f.area e.geometry)⟩
  have ob1 : observe (address l.actualEntry 40) 40 s = event p 40 [(.read,connection a + 72,8)] := by
    have val : s.regs.get? .x9 = some (connection a) := h.connPtr
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r1 := one_load8 (src := 9) (dst := 5) e pc0 (by decide) (by decide) (by decide)
    (connection a) h.connPtr 72 rfl (connection a + 72) rfl scope0
  dsimp only at r1
  rw [fv] at r1
  let s1 := regStep l.actualEntry 40 s 5 (flags a)
  have pc1 : At (a := a) l s1 44 := r1.2
  rw [ob1] at r1
  have w1_2 : HasWord s1 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have w1_9 : HasWord s1 9 (connection a) := regStep_keeps h.connPtr (by decide) (by decide) (by decide)
  have w1_10 : HasWord s1 10 (p.state) := regStep_keeps h.base (by decide) (by decide) (by decide)
  have w1_25 : HasWord s1 25 (reg a.initial .x25) := regStep_keeps h.fixed.2.1 (by decide) (by decide) (by decide)
  have w1_26 : HasWord s1 26 (reg a.initial .x26) := regStep_keeps h.fixed.2.2.1 (by decide) (by decide) (by decide)
  have w1_27 : HasWord s1 27 (reg a.initial .x27) := regStep_keeps h.fixed.2.2.2 (by decide) (by decide) (by decide)
  have w1_5 : HasWord s1 5 (flags a) := word_set (by decide) _
  have r2 := one_ori (src := 5) (dst := 5) e pc1 (by decide) (by decide) (by decide) (flags a) w1_5 18 rfl
  let s2 := regStep l.actualEntry 44 s1 5 (flags a ||| 18)
  have pc2 : At (a := a) l s2 48 := r2.2
  have w2_2 : HasWord s2 2 (frame p) := regStep_keeps w1_2 (by decide) (by decide) (by decide)
  have w2_9 : HasWord s2 9 (connection a) := regStep_keeps w1_9 (by decide) (by decide) (by decide)
  have w2_10 : HasWord s2 10 (p.state) := regStep_keeps w1_10 (by decide) (by decide) (by decide)
  have w2_25 : HasWord s2 25 (reg a.initial .x25) := regStep_keeps w1_25 (by decide) (by decide) (by decide)
  have w2_26 : HasWord s2 26 (reg a.initial .x26) := regStep_keeps w1_26 (by decide) (by decide) (by decide)
  have w2_27 : HasWord s2 27 (reg a.initial .x27) := regStep_keeps w1_27 (by decide) (by decide) (by decide)
  have w2_5 : HasWord s2 5 (flags a ||| 18) := word_set (by decide) _
  have rv : mappedBytes (mapping a s2) (connection a + 16) 8 = role a := by
    have eq := prior_word (s := s2) h.view e r
    rw [staged_word old 16 (by decide)] at eq
    exact eq
  have scope2 : canRead p (connection a + 16) 8 := ⟨Or.inr (Or.inr (Or.inr rfl)),r.aligned e.geometry,Or.inl (r.area e.geometry)⟩
  have ob3 : observe (address l.actualEntry 48) 48 s2 = event p 48 [(.read,connection a + 16,8)] := by
    have val : s2.regs.get? .x9 = some (connection a) := w2_9
    unfold event
    rw [entry]
    simp [observe,reg,val,localWord,slot]
  have r3 := one_load8 (src := 9) (dst := 6) e pc2 (by decide) (by decide) (by decide)
    (connection a) w2_9 16 rfl (connection a + 16) rfl scope2
  dsimp only at r3
  rw [rv] at r3
  let s3 := regStep l.actualEntry 48 s2 6 (role a)
  have pc3 : At (a := a) l s3 52 := r3.2
  rw [ob3] at r3
  have w3_2 : HasWord s3 2 (frame p) := regStep_keeps w2_2 (by decide) (by decide) (by decide)
  have w3_9 : HasWord s3 9 (connection a) := regStep_keeps w2_9 (by decide) (by decide) (by decide)
  have w3_10 : HasWord s3 10 (p.state) := regStep_keeps w2_10 (by decide) (by decide) (by decide)
  have w3_25 : HasWord s3 25 (reg a.initial .x25) := regStep_keeps w2_25 (by decide) (by decide) (by decide)
  have w3_26 : HasWord s3 26 (reg a.initial .x26) := regStep_keeps w2_26 (by decide) (by decide) (by decide)
  have w3_27 : HasWord s3 27 (reg a.initial .x27) := regStep_keeps w2_27 (by decide) (by decide) (by decide)
  have w3_5 : HasWord s3 5 (flags a ||| 18) := regStep_keeps w2_5 (by decide) (by decide) (by decide)
  have w3_6 : HasWord s3 6 (role a) := word_set (by decide) _
  have path := ((r1.1.append r2.1).append r3.1)
  have route : Steps p.entry (testTrace a) s s3 := by
    unfold testTrace event
    dsimp only
    unfold event at path
    rw [entry] at path
    simp only [entry, buffer_entry e]
    exact path
  have hit : AtSite a s3 52 := by unfold AtSite; rw [buffer_entry e];exact pc3.pc
  exact ⟨s3,route,⟨w3_2,⟨pc3.frame,w3_25,w3_26,w3_27⟩,h.saved,h.writes⟩,
    hit,w3_10,w3_9,h.firstWord,h.scratch.regStep.regStep.regStep,w3_5,w3_6,h.view⟩

end Quic.HandshakeComplete.Machine.RISCV64
