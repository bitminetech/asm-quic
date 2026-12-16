import Proofs.QuicHandshakeCompleteX86Request
import Proofs.QuicHandshakeCompleteBits

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

def flags (a : Invocation os) := flagsWord (arena a a.initial) (index a)
def role (a : Invocation os) := roleWord (arena a a.initial) (index a)
def chosen (a : Invocation os) := completed (arena a a.initial) (index a)
abbrev Server (a : Invocation os) := server (arena a a.initial) (index a)

theorem as_server (a : Invocation os) : Server a ↔ role a ≠ 0 := is_server

theorem conn_field (a : Invocation os) (d : Nat) (fit : d+8 ≤ 2520) (al : d%8 = 0) :
    Field (buffers a) (connection a + BitVec.ofNat 64 d) (index a + d) :=
  Input.connField (mem := bytes a.initial.mem) (p := buffers a) a.input d fit al

structure Tested (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s 48
  base : s.regs.rdi = (buffers a).state
  connPtr : s.regs.rbx = connection a
  request : s.regs.rsi = (buffers a).request
  zero : s.flags.zf = (role a == 0)
  view : View (buffers a) (arena a s) (pending (arena a a.initial) (index a))

def testTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨addr p.entry 30,5,[(.read,connection a + 72,8),(.write,connection a + 72,8)]⟩,
   ⟨addr p.entry 35,8,[(.write,connection a + 8,8)]⟩,
   ⟨addr p.entry 43,5,[(.read,connection a + 16,8)]⟩]

theorem test_run (e : Loaded l a) (h : Pointed a s) :
    ∃ t, Steps (buffers a).entry (testTrace a) s t ∧ Tested a t := by
  let p := buffers a
  have image := h.image e
  have f : Field p (connection a + 72) (index a + 72) := conn_field a 72 (by decide) (by decide)
  have r : Field p (connection a + 16) (index a + 16) := conn_field a 16 (by decide) (by decide)
  have old : Handshake (arena a a.initial) p.extent (index a) := a.input
  have fv := prior_word h.view e f
  rw [staged_word old 72 (by decide)] at fv
  let u1 := scalar p.entry s 30
  let u2 := scalar p.entry u1 35
  let t := scalar p.entry u2 43
  have code := canonical_code e
  have field : Field p (connection a + 8) (index a + 8) := conn_field a 8 (by decide) (by decide)
  have mem1 : u1.mem = s.mem.writeSize .q (connection a + 72) (flags a ||| 18) := by
    change s.mem.writeSize .q (s.regs.rbx + 72) (s.mem.readSize .q (s.regs.rbx+72) ||| 18) = _
    rw [h.connPtr,fv];rfl
  obtain ⟨c1,v1⟩ := Control.store h.toControl e h.view f (flags a ||| 18) mem1 h.running h.sp h.fixed
  unfold flags at v1
  rw [announce_flags] at v1
  have mem2 : u2.mem = u1.mem.writeSize .q (connection a + 8) 2 := by
    change u1.mem.writeSize .q (s.regs.rbx + 8) 2 = _
    rw [h.connPtr]
  obtain ⟨c2,v2⟩ := Control.store c1 e v1 field 2 mem2 h.running h.sp h.fixed
  rw [announce_state] at v2
  have rv := prior_word v2 e r
  rw [pending_role old] at rv
  have path := scalarStep (s := s) 30 (by decide) image h.pc h.running code (by intro bad; contradiction)
    (scalarStep (s := u1) 35 (by decide) (c1.image e) rfl h.running code (by intro bad; contradiction)
    (scalarStep (s := u2) 43 (by decide) (c2.image e) rfl h.running code (by intro bad; contradiction)
    (.stop t)))
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,c2.saved,c2.writes⟩,rfl,h.base,h.connPtr,h.request,?_,v2⟩
  · have ptr : u1.regs.rbx = connection a := h.connPtr
    have ptr2 : u2.regs.rbx = connection a := h.connPtr
    simpa only [testTrace,observe,h.connPtr,ptr,ptr2] using path
  · change (Flags.sub .q (u2.mem.readSize .q (s.regs.rbx + 16)) 0 u2.flags).zf = _
    rw [h.connPtr,rv]
    simp [Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,
      Quic.Rd8.X86_64.allOnes,role]

end Quic.HandshakeComplete.Machine.X86_64
